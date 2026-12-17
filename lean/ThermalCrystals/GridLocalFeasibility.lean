import ThermalCrystals.GridWitnessUniform
import ThermalCrystals.GridValueFunction

/-! # Class-uniform local feasibility and free-energy upper bound -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer
open DensityMatrix OperatorLayerEntropy

theorem fibreEntropy_nonpos {L : Lattice} {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (γ : FibreState L κ) :
    fibreEntropy hκ γ ≤ 0 := by
  apply tsum_nonpos
  intro i
  exact neg_nonpos.mpr (fdEntropy_nonneg (γ.matrix.occ_nonneg i) (γ.matrix.occ_le_two i))

/-- A common fibre kinetic bound bounds the grid free energy, independently of G. -/
theorem gridObjective_le_kinetic_bound {L : Lattice} {G : ℕ} (hG : 0 < G)
    (β : ℝ) (hβ : 0 < β) (γ : GridStates L G) {B : ℝ}
    (hB : ∀ j, fibreKinetic (γ j) ≤ B) : gridObjective hG β hβ γ ≤ B := by
  have hfe (j : Fin 3 → Fin G) : fibreKinetic (γ j) +
      β⁻¹ * fibreEntropy (gridPoint_mem_BZ hG j) (γ j) ≤ B := by
    have hh := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hβ.le)
      (fibreEntropy_nonpos (gridPoint_mem_BZ hG j) (γ j))
    linarith [hB j]
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => hfe j)) (gridWeight_pos hG).le
  have hmass : gridWeight G hG * (∑ _j : Fin 3 → Fin G, B) = B := by
    rw [Finset.mul_sum, ← Finset.sum_mul, sum_gridWeight, one_mul]
  change gridWeight G hG * (∑ j : Fin 3 → Fin G,
    (fibreKinetic (γ j) + β⁻¹ * fibreEntropy (gridPoint_mem_BZ hG j) (γ j))) ≤ B
  exact hh.trans_eq hmass

/-- One local witness-energy bound for an entire positive bounded H1 class. The
profile is the probability-cell density σ=L.vol*ρ. Weights and all constants are
chosen before σ, ρ, G and the variation; constants and changes of mass are retained. -/
theorem uniform_relative_grid_feasibility (L : Lattice) (β : ℝ) (hβ : 0 < β)
    {m M R : ℝ} (hm : 0 < m) (hM : 0 < M) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : Cell → ℝ,
      ∀ hσm : AEStronglyMeasurable σ μcell,
      ∀ hσb : ∀ θ, m ≤ σ θ ∧ σ θ ≤ M,
      MemH1 (fun θ => (σ θ : ℂ)) → profileH1Size (fun θ => (σ θ : ℂ)) ≤ R →
      ∀ ρ : Cell → ℝ, (∀ θ, σ θ = L.vol * ρ θ) →
      ∀ G, ∀ hG : 0 < G, ∀ u : VariationSpace L,
      weightedVariationNorm L σ hσm M (fun θ => (hσb θ).2) u < 1 / 2 →
      ∃ γ : GridStates L G, HasGridDensity hG γ (relativeDensity L ρ u) ∧
        gridObjective hG β hβ γ ≤ B := by
  let U := (1 + (Real.sqrt m)⁻¹) / 2
  let C := 7 + (3 / 2 : ℝ) * (kinCoercConst L)⁻¹
  let H := 2 * M + (4 * (m / 2))⁻¹ * (2 * M ^ 2 * (2 + 2 * C * U ^ 2) + 8 * R)
  have hcoerc := kinCoercConst_pos L
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨B, hB, hwitness⟩ := uniform_profile_witness L (M := 2 * M) (R := H) (by positivity) hH
  refine ⟨B, hB, ?_⟩
  intro σ hσm hσb hσH hσR ρ heρ G hG u hu
  let W := weightedVariationNorm L σ hσm M (fun θ => (hσb θ).2) u
  have hval : ‖variationValue L u‖ ≤ 1 / 2 :=
    (show ‖variationValue L u‖ ≤ W from le_add_of_nonneg_right (norm_nonneg _)).trans hu.le
  have hgraph : ‖u‖ ≤ U := by
    have hh := variation_norm_le_weighted L σ hσm M (fun θ => (hσb θ).2)
      hm (fun θ => (hσb θ).1) u
    have hi := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ 1 + (Real.sqrt m)⁻¹ by positivity)
    dsimp only [U]
    nlinarith
  have hr := relative_root_size_bound L hσm hσH hm hσb hσR u hval
  let τ : Cell → ℝ := fun θ => σ θ * (1 + variationRep u θ)
  have hτm : AEStronglyMeasurable τ μcell := hσm.mul
    (aestronglyMeasurable_const.add ((Lp.aestronglyMeasurable (variationValue L u)).congr (variationRep_ae u).symm))
  have hsize : profileH1Size (fun θ => (Real.sqrt (τ θ) : ℂ)) ≤ H := by
    apply hr.2.2.trans
    dsimp only [H]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (4 * (m / 2))⁻¹)
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * M ^ 2)
    have hs : ‖u‖ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgraph 2
    have hh := mul_le_mul_of_nonneg_left hs hC
    change C * ‖u‖ ^ 2 ≤ C * U ^ 2 at hh
    change 2 + 2 * C * ‖u‖ ^ 2 ≤ 2 + 2 * C * U ^ 2
    nlinarith
  obtain ⟨η, hd, hT, hkin, _, _⟩ := hwitness τ
    (fun θ => (half_pos hm).trans_le (hr.1 θ).1) hτm (fun θ => (hr.1 θ).2) hr.2.1 hsize
  let γ : GridStates L G := fun j => ⟨η, hT _ (gridPoint_mem_BZ hG j)⟩
  refine ⟨γ, ?_, gridObjective_le_kinetic_bound hG β hβ γ
    (fun j => hkin _ (gridPoint_mem_BZ hG j) _)⟩
  filter_upwards [hd, variationRep_ae u] with θ hdθ huθ
  change L.vol * (ρ θ * (1 + variationValue L u θ)) = gridWeight G hG * ∑ _j : Fin 3 → Fin G, η.density θ
  rw [hdθ]
  have hmass : gridWeight G hG * (∑ _j : Fin 3 → Fin G, τ θ) = τ θ := by
    rw [Finset.mul_sum, ← Finset.sum_mul, sum_gridWeight, one_mul]
  rw [hmass]
  dsimp only [τ]
  rw [heρ θ, huθ]
  ring

end ThermalCrystals.GridMinimizer
