import ThermalCrystals.Ground.NormingWavePropagation

/-! # Exponential weights on the variational resolvent and the norming wave filters -/

noncomputable section
open scoped InnerProductSpace
namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Test the shifted weak equation with the square of the multiplier. The input is the
quadratic form IMS inequality for one weight; the output bounds the weighted physical
resolvent itself. The coercive unit comes from the contraction of the form embedding. -/
theorem normingShiftedResolvent_weight {ι : Q →L[ℂ] K} (hc : ‖ι‖ ≤ 1)
    (W : K →L[ℂ] K) (B : Q → Q) (intertwine : ∀ z, ι (B z) = W (ι z))
    (symmetric : ∀ z y, inner ℂ z (W y) = inner ℂ (W z) y)
    (κ cost : ℝ) (ims : ∀ z, ‖B z‖^2 ≤ (inner ℂ z (B (B z))).re + cost*‖W (ι z)‖^2)
    (v : K) :
    (1 + κ^2 - cost) * ‖W (normingShiftedResolvent ι κ v)‖ ≤ ‖W v‖ := by
  obtain ⟨z,eq,weak⟩ := normingShiftedResolvent_weak ι κ v
  rw [← eq]
  have hc' : ‖W (ι z)‖ ≤ ‖B z‖ := by
    rw [← intertwine]
    exact (ι.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _))
  have he := congrArg Complex.re (weak (B (B z)))
  rw [intertwine,intertwine,symmetric (ι z),symmetric v] at he
  have self (y : K) : inner ℂ y y = ((‖y‖^2 : ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [self,← Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re] at he
  have cs : (inner ℂ (W v) (W (ι z))).re ≤ ‖W v‖*‖W (ι z)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hz : ‖W (ι z)‖ = 0
  · simp [hz]
  · apply le_of_mul_le_mul_right (a := ‖W (ι z)‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith only [sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _)) hc', ims z,he,cs]

/-- At α = √2 κ the kinetic IMS cost is κ². Separated source and receiver weights
therefore give the full exponential off-diagonal resolvent estimate. -/
theorem normingShiftedResolvent_offDiagonal {ι : Q →L[ℂ] K} (hc : ‖ι‖ ≤ 1)
    (u v : K) (κ D : ℝ) (W : K →L[ℂ] K) (B : Q → Q)
    (intertwine : ∀ z, ι (B z) = W (ι z))
    (symmetric : ∀ z y, inner ℂ z (W y) = inner ℂ (W z) y)
    (ims : ∀ z, ‖B z‖^2 ≤ (inner ℂ z (B (B z))).re + κ^2*‖W (ι z)‖^2)
    (source : W v = v) (receiver : ∃ u' : K, W u' = u ∧ ‖u'‖ ≤ Real.exp (-(D*κ))*‖u‖) :
    ‖inner ℂ u (normingShiftedResolvent ι κ v)‖ ≤ (‖u‖*‖v‖)*Real.exp (-(D*κ)) := by
  have bound := normingShiftedResolvent_weight hc W B intertwine symmetric κ (κ^2) ims v
  rw [add_sub_cancel_right,one_mul,source] at bound
  obtain ⟨u',hu',small⟩ := receiver
  rw [←hu',←symmetric]
  calc _ ≤ ‖u'‖ * ‖W (normingShiftedResolvent ι κ v)‖ := norm_inner_le_norm _ _
       _ ≤ (Real.exp (-(D*κ))*‖u‖)*‖v‖ := mul_le_mul small bound (norm_nonneg _) (by positivity)
       _ = _ := by rw [hu']; ring

end ThermalCrystals.Ground
