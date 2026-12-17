import ThermalCrystals.GridStateMixture
import ThermalCrystals.GridRelativeProfile

/-! # Convexity of the actual constrained grid free-energy value function -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Actual grid mixtures preserve the aggregate density and obey the convex energy bound. -/
theorem grid_convex_mixture {L : Lattice} {G : ℕ} (hG : 0 < G)
    (β : ℝ) (hβ : 0 < β) (γ η : GridStates L G) {ρ₀ ρ₁ : Cell → ℝ}
    (hγ : HasGridDensity hG γ ρ₀) (hη : HasGridDensity hG η ρ₁)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    ∃ ν : GridStates L G,
      HasGridDensity hG ν (fun θ => a * ρ₀ θ + c * ρ₁ θ) ∧
      gridObjective hG β hβ ν ≤ a * gridObjective hG β hβ γ + c * gridObjective hG β hβ η := by
  choose ν hd hk he using fun j => fibre_convex_mixture (gridPoint_mem_BZ hG j) β hβ (γ j) (η j) ha hc hac
  refine ⟨ν, ?_, ?_⟩
  · filter_upwards [hγ, hη, ae_all_iff.mpr hd] with θ hγθ hηθ hνθ
    change L.vol * (a * ρ₀ θ + c * ρ₁ θ) = gridWeight G hG * ∑ j : Fin 3 → Fin G, (ν j).matrix.density θ
    simp_rw [hνθ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
    have hh := mul_le_mul_of_nonneg_left hsum (gridWeight_pos hG).le
    change gridWeight G hG * (∑ j : Fin 3 → Fin G, (fibreKinetic (ν j) +
      β⁻¹ * fibreEntropy (gridPoint_mem_BZ hG j) (ν j))) ≤ _
    calc
      _ ≤ gridWeight G hG * (∑ j : Fin 3 → Fin G,
        (a * (fibreKinetic (γ j) + β⁻¹ * fibreEntropy (gridPoint_mem_BZ hG j) (γ j)) +
        c * (fibreKinetic (η j) + β⁻¹ * fibreEntropy (gridPoint_mem_BZ hG j) (η j)))) := hh
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [gridObjective, gridFreeEnergy, DensityMatrix.freeEnergy, fibreKinetic, fibreEntropy]
        ring

/-- The set of actual finite free-energy values at a physical density. -/
def gridValues {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    (ρ : Cell → ℝ) : Set ℝ :=
  {f | ∃ γ : GridStates L G, HasGridDensity hG γ ρ ∧ f = gridObjective hG β hβ γ}

/-- The partially finite value function is used only on its explicit feasible domain. -/
def gridValue {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    (ρ : Cell → ℝ) (u : VariationSpace L) : ℝ :=
  sInf (gridValues (L := L) hG β hβ (relativeDensity L ρ u))

/-- Full finite domain, including constant variations and changes of total mass. -/
def gridValueDomain {L : Lattice} {G : ℕ} (hG : 0 < G) (ρ : Cell → ℝ) : Set (VariationSpace L) :=
  {u | ∃ γ : GridStates L G, HasGridDensity hG γ (relativeDensity L ρ u)}

theorem gridValues_bddBelow {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    (ρ : Cell → ℝ) : BddBelow (gridValues (L := L) hG β hβ ρ) := by
  obtain ⟨C, hC⟩ := gridObjective_coercive L hβ
  refine ⟨-C, ?_⟩
  rintro f ⟨γ, _, rfl⟩
  have h := hC G hG γ
  have hk := gridKinetic_nonneg hG γ
  linarith

theorem gridValue_le {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    (ρ : Cell → ℝ) (u : VariationSpace L) (γ : GridStates L G)
    (hd : HasGridDensity hG γ (relativeDensity L ρ u)) :
    gridValue (L := L) hG β hβ ρ u ≤ gridObjective hG β hβ γ :=
  csInf_le (gridValues_bddBelow (L := L) hG β hβ _) ⟨γ, hd, rfl⟩

/-- At every point of the full feasible domain, the value is an attained actual grid energy. -/
theorem gridValue_attained {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    {ρ : Cell → ℝ} (hρ : Integrable ρ μcell) (u : VariationSpace L)
    (hu : u ∈ gridValueDomain (L := L) hG ρ) :
    ∃ γ : GridStates L G, HasGridDensity hG γ (relativeDensity L ρ u) ∧
      gridValue (L := L) hG β hβ ρ u = gridObjective hG β hβ γ := by
  obtain ⟨γ, hd, hmin⟩ := attainment_of_grid_feasibility hG β hβ
    (relativeDensity_integrable hρ u) hu
  refine ⟨γ, hd, le_antisymm (gridValue_le hG β hβ ρ u γ hd) ?_⟩
  change gridObjective hG β hβ γ ≤ sInf (gridValues (L := L) hG β hβ (relativeDensity L ρ u))
  refine le_csInf (s := gridValues (L := L) hG β hβ (relativeDensity L ρ u)) ?_ ?_
  · exact ⟨gridObjective hG β hβ γ, γ, hd, rfl⟩
  · rintro f ⟨η, hη, rfl⟩
    exact hmin η hη

/-- The full finite domain is convex by mixtures of actual admissible spectral states. -/
theorem gridValueDomain_convex {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    (ρ : Cell → ℝ) : Convex ℝ (gridValueDomain (L := L) hG ρ) := by
  rintro u ⟨γ, hdγ⟩ v ⟨η, hdη⟩ a c ha hc hac
  obtain ⟨ν, hdν, _⟩ := grid_convex_mixture hG β hβ γ η hdγ hdη ha hc hac
  refine ⟨ν, ?_⟩
  filter_upwards [hdν, relativeDensity_affine L ρ u v hac] with θ hdθ haθ
  change L.vol * relativeDensity L ρ (a • u + c • v) θ = _
  rw [haθ]
  exact hdθ

/-- Convexity of the actual constrained free-energy value, with all spectral, density,
kinetic and entropy mixture transfers discharged. -/
theorem gridValue_convexOn {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    {ρ : Cell → ℝ} (hρ : Integrable ρ μcell) :
    ConvexOn ℝ (gridValueDomain (L := L) hG ρ) (gridValue (L := L) hG β hβ ρ) := by
  refine ⟨gridValueDomain_convex hG β hβ ρ, ?_⟩
  intro u hu v hv a c ha hc hac
  obtain ⟨γ, hdγ, hγ⟩ := gridValue_attained hG β hβ hρ u hu
  obtain ⟨η, hdη, hη⟩ := gridValue_attained hG β hβ hρ v hv
  obtain ⟨ν, hdν, hν⟩ := grid_convex_mixture hG β hβ γ η hdγ hdη ha hc hac
  have hd : HasGridDensity hG ν (relativeDensity L ρ (a • u + c • v)) := by
    filter_upwards [hdν, relativeDensity_affine L ρ u v hac] with θ hdθ haθ
    change L.vol * relativeDensity L ρ (a • u + c • v) θ = _
    rw [haθ]
    exact hdθ
  change gridValue (L := L) hG β hβ ρ (a • u + c • v) ≤ a * gridValue (L := L) hG β hβ ρ u + c * gridValue (L := L) hG β hβ ρ v
  rw [hγ, hη]
  exact (gridValue_le hG β hβ ρ _ ν hd).trans hν

end ThermalCrystals.GridMinimizer
