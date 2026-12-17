import ThermalCrystals.Ground.TwoHoleMask

/-! # Theorem M: the fixed receiver test and the first-tag source cut -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

/-- A frozen test of the second-trace equation is supported on each sharp exterior up to the smooth mask scale.
Self-adjointness also lets the same test drop the mask on the source side. -/
theorem m3_fixed_receiver_support {S : Lattice} {n : ℕ} {c R : Cell} {σ β : ℝ}
    {Θ : ColumnSpace' S n} (hσ : 0 < σ) (hβ : β ≤ σ)
    (fix : twoHoleSmoothMask S n c R σ Θ = Θ) :
    (∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → p ∈ twoHoleSupport c R β n) ∧
      (∀ v, inner ℂ Θ (twoHoleSmoothMask S n c R σ v) = inner ℂ Θ v) := by
  refine ⟨?_, ?_⟩
  · have h := twoHoleSmoothMask_coe S n c R σ Θ
    rw [fix] at h
    filter_upwards [h] with p hp hne
    have hmem : p ∈ twoHoleSupport c R σ n := by
      by_contra hn
      have hz : twoHoleSymbol c R σ n p = 0 := by simp [twoHoleSymbol, hn]
      rw [twoHoleSmooth_eq_zero hσ hz, Complex.ofReal_zero, zero_mul] at hp
      exact hne hp
    exact fun i => ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
  · intro v
    have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleSmoothMask S n c R σ)) Θ v
    change inner ℂ (twoHoleSmoothMask S n c R σ Θ) v =
      inner ℂ Θ (twoHoleSmoothMask S n c R σ v) at hs
    rw [fix] at hs
    exact hs.symm

end ThermalCrystals.Ground
