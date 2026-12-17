import ThermalCrystals.GridEnergyBase
import ThermalCrystals.GridWeightedVariation

/-!
# Quantitative support on the full density-weighted variation space

This transfers the proved geometric separation theorem to the exact variation space
and norm used by the grid minimization. Instantiating the convex function with the constrained
grid free-energy value function is a separate analytical step.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.GridMinimizer

/-- A bounded convex function on a weighted neighborhood has a support on its entire
convex finite domain. All variations, including constants, are allowed. The support
bound contains no finite-grid parameter. -/
theorem support_of_weighted_ball (L : Lattice) (σ : Cell → ℝ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M)
    {m : ℝ} (hm : 0 < m) (hlo : ∀ θ, m ≤ σ θ)
    {D : Set (VariationSpace L)} {F : VariationSpace L → ℝ} {r B : ℝ}
    (h0 : (0 : VariationSpace L) ∈ D) (hF : ConvexOn ℝ D F) (hr : 0 < r)
    (hball : ∀ u, weightedVariationNorm L σ hσm M hM u < r → u ∈ D)
    (hbound : ∀ u, weightedVariationNorm L σ hσm M hM u < r → |F u| ≤ B) :
    ∃ ℓ : VariationSpace L →L[ℝ] ℝ, SupportsAtZero D F ℓ ∧
      ∀ u, |ℓ u| ≤
        (8 * B * (1 + 3 * Real.sqrt M) / r * (1 + (Real.sqrt m)⁻¹)) *
          weightedVariationNorm L σ hσm M hM u := by
  let C := 1 + 3 * Real.sqrt M
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : 0 < r / C := div_pos hr hC
  have hsmall (u : VariationSpace L) (hu : u ∈ ball 0 (r / C)) :
      weightedVariationNorm L σ hσm M hM u < r := by
    have hn : ‖u‖ < r / C := by simpa using hu
    have hmul : C * ‖u‖ < r := by
      simpa only [mul_comm] using (lt_div_iff₀ hC).mp hn
    exact (weightedVariationNorm_le L σ hσm M hM u).trans_lt hmul
  obtain ⟨ℓ, hs, hn⟩ := support_of_convex_ball h0 hF hR
    (fun u hu => hball u (hsmall u hu)) (fun u hu => hbound u (hsmall u hu))
  have hB : 0 ≤ B := (abs_nonneg (F 0)).trans (hbound 0 (by
    simpa [weightedVariationNorm] using hr))
  have hn' : ‖ℓ‖ ≤ 8 * B * C / r := by
    convert hn using 1
    field_simp
  refine ⟨ℓ, hs, fun u => ?_⟩
  calc
    |ℓ u| ≤ ‖ℓ‖ * ‖u‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm u
    _ ≤ (8 * B * C / r) *
        ((1 + (Real.sqrt m)⁻¹) * weightedVariationNorm L σ hσm M hM u) :=
      mul_le_mul hn' (variation_norm_le_weighted L σ hσm M hM hm hlo u)
        (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [C]; ring

end ThermalCrystals.GridMinimizer
