import ThermalCrystals.ContinuumTargetTrial
import ThermalCrystals.GridLocalFeasibility
import ThermalCrystals.GridWeightedSupport
import ThermalCrystals.GridFeasibility

/-! # Uniform weighted support of the actual constrained value function -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Uniform support for a bounded positive Fourier-H1 profile class. The constants are
chosen before the target, its spectral minimizer, and the grid size. -/
theorem uniform_grid_support_h1 (L : Lattice) (β : ℝ) (hβ : 0 < β)
    {m M R : ℝ} (hm : 0 < m) (hM : 0 < M) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : Cell → ℝ,
      ∀ hσm : AEStronglyMeasurable σ μcell,
      ∀ hσb : ∀ θ, m ≤ σ θ ∧ σ θ ≤ M,
      MemH1 (fun θ => (σ θ : ℂ)) → profileH1Size (fun θ => (σ θ : ℂ)) ≤ R →
      ∀ ρ : Cell → ℝ, Integrable ρ μcell → (∀ θ, σ θ = L.vol * ρ θ) →
      ∀ G, ∀ hG : 0 < G, ∃ ℓ : VariationSpace L →L[ℝ] ℝ,
        SupportsAtZero (gridValueDomain (L := L) hG ρ) (gridValue hG β hβ ρ) ℓ ∧
        ∀ u, |ℓ u| ≤ C * weightedVariationNorm L σ hσm M (fun θ => (hσb θ).2) u := by
  obtain ⟨B, hB, hlocal⟩ := uniform_relative_grid_feasibility L β hβ hm hM hR
  obtain ⟨A, hA⟩ := gridObjective_coercive L hβ
  let C := 8 * (B + |A|) * (1 + 3 * Real.sqrt M) / (1 / 2) * (1 + (Real.sqrt m)⁻¹)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro σ hσm hσb hσH hσR ρ hρ heρ G hG
  have hball (u : VariationSpace L)
      (hu : weightedVariationNorm L σ hσm M (fun θ => (hσb θ).2) u < 1 / 2) :
      u ∈ gridValueDomain hG ρ := by
    obtain ⟨γ, hd, _⟩ := hlocal σ hσm hσb hσH hσR ρ heρ G hG u hu
    exact ⟨γ, hd⟩
  have h0 : (0 : VariationSpace L) ∈ gridValueDomain hG ρ :=
    hball 0 (by norm_num [weightedVariationNorm])
  have hbound (u : VariationSpace L)
      (hu : weightedVariationNorm L σ hσm M (fun θ => (hσb θ).2) u < 1 / 2) :
      |gridValue hG β hβ ρ u| ≤ B + |A| := by
    obtain ⟨γ, hd, hupper⟩ := hlocal σ hσm hσb hσH hσR ρ heρ G hG u hu
    have hvalupper := (gridValue_le hG β hβ ρ u γ hd).trans hupper
    obtain ⟨η, _, hη⟩ := gridValue_attained hG β hβ hρ u (hball u hu)
    have hcoer := hA G hG η
    have hkin := gridKinetic_nonneg hG η
    have hvalLower : -A ≤ gridValue hG β hβ ρ u := by rw [hη]; linarith
    rw [abs_le]
    constructor <;> linarith [le_abs_self A, abs_nonneg A]
  obtain ⟨ℓ, hs, hn⟩ := support_of_weighted_ball L σ hσm M (fun θ => (hσb θ).2)
    hm (fun θ => (hσb θ).1) h0 (gridValue_convexOn hG β hβ hρ)
    (by norm_num : (0 : ℝ) < 1 / 2) hball hbound
  exact ⟨ℓ, hs, hn⟩

/-- Part of node R1.2, with its uniformity quantifiers. The support is for the actual
constrained value on its full finite domain. The constant depends only on L, β, p,
m, M and K, and is chosen before the target and every positive grid. This theorem
holds for the larger bounded distributional-Laplacian class, so also for smooth targets. -/
theorem uniform_grid_value_support (L : Lattice) (β : ℝ) (hβ : 0 < β)
    {m M K p : ℝ} (hm : 0 < m) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ g : Cell → ℝ, ∀ hlap : IsLaplacian L ρ g,
      ∀ hρ : ∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M,
      eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ G, ∀ hG : 0 < G, ∃ ℓ : VariationSpace L →L[ℝ] ℝ,
        SupportsAtZero (gridValueDomain (L := L) hG ρ) (gridValue hG β hβ ρ) ℓ ∧
        ∀ u, |ℓ u| ≤ C * weightedVariationNorm L (fun θ => L.vol * ρ θ)
          (hlap.1.const_mul L.vol).aestronglyMeasurable (L.vol * M)
          (fun θ => mul_le_mul_of_nonneg_left (hρ θ).2 (vol_pos L).le) u := by
  by_cases hM : 0 < M
  · let R := 7 * M ^ 2 + (kinCoercConst L)⁻¹ * ((M / 2) * |K|)
    have hcoerc := kinCoercConst_pos L
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hv := vol_pos L
    obtain ⟨C, hC, hs⟩ := uniform_grid_support_h1 L β hβ (mul_pos hv hm) (mul_pos hv hM)
      (show 0 ≤ L.vol ^ 2 * R by positivity)
    refine ⟨C, hC, ?_⟩
    intro ρ g hlap hρ hK G hG
    have hρabs : ∀ᵐ θ ∂μcell, |ρ θ| ≤ M := Eventually.of_forall fun θ => by
      rw [abs_of_nonneg (hm.le.trans (hρ θ).1)]
      exact (hρ θ).2
    have hh := target_h1_bound L ρ g hlap hM.le hρabs hp hK
    let σ : Cell → ℝ := fun θ => L.vol * ρ θ
    have he : (fun θ => (σ θ : ℂ)) = (L.vol : ℂ) • (fun θ => (ρ θ : ℂ)) := by
      funext θ
      simp only [σ, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have hσH : MemH1 (fun θ => (σ θ : ℂ)) := by
      rw [he]
      exact memH1_smul hh.1 (L.vol : ℂ)
    have hσR : profileH1Size (fun θ => (σ θ : ℂ)) ≤ L.vol ^ 2 * R := by
      rw [he, profileH1Size_smul hh.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
      exact mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)
    exact hs σ (hlap.1.const_mul L.vol).aestronglyMeasurable
      (fun θ => ⟨mul_le_mul_of_nonneg_left (hρ θ).1 hv.le,
        mul_le_mul_of_nonneg_left (hρ θ).2 hv.le⟩) hσH hσR ρ hlap.1 (fun _ => rfl) G hG
  · refine ⟨0, le_rfl, ?_⟩
    intro ρ g hlap hρ hK G hG
    exact (hM (hm.trans_le ((hρ 0).1.trans (hρ 0).2))).elim

/-- Part of node R1.2, for every smooth target in the quantitative class: actual constrained
attainment and a support on the full weighted space. Faithful feasibility is proved
separately by grid_feasibility. No temporary or classical input replaces a proof step. -/
theorem grid_minimizer_and_support (L : Lattice) (β : ℝ) (hβ : 0 < β)
    {m M K p : ℝ} (hm : 0 < m) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ g : Cell → ℝ, IsSmoothCell ρ →
      ∀ hlap : IsLaplacian L ρ g, ∀ hρ : ∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M,
      eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ G, ∀ hG : 0 < G,
      (∃ γ : GridStates L G, HasGridDensity hG γ ρ ∧
        ∀ η : GridStates L G, HasGridDensity hG η ρ →
          gridObjective hG β hβ γ ≤ gridObjective hG β hβ η) ∧
      (∃ ℓ : VariationSpace L →L[ℝ] ℝ,
        SupportsAtZero (gridValueDomain (L := L) hG ρ) (gridValue hG β hβ ρ) ℓ ∧
        ∀ u, |ℓ u| ≤ C * weightedVariationNorm L (fun θ => L.vol * ρ θ)
          (hlap.1.const_mul L.vol).aestronglyMeasurable (L.vol * M)
          (fun θ => mul_le_mul_of_nonneg_left (hρ θ).2 (vol_pos L).le) u) := by
  obtain ⟨C, hC, hs⟩ := uniform_grid_value_support L β hβ (M := M) (K := K) hm hp
  refine ⟨C, hC, ?_⟩
  intro ρ g _ hlap hρ hK G hG
  exact ⟨constrained_grid_minimizer hG β hβ ρ g hlap hm hρ,
    hs ρ g hlap hρ hK G hG⟩

end ThermalCrystals.GridMinimizer
