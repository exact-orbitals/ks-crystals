import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.SobolevTraceMixedTrace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Theorem M: pass a tested lifted row to the axis

The test in the receiver variable is represented by bounded functionals on the
kinetic and form slice spaces. The row is only required for almost every first
tag. Its radial drift term tends to zero on these slices: the drift coefficients
are bounded and the first derivative traces vanish by evenness. No pointwise
value of the lifted equation at the axis is assumed.
-/

noncomputable section

open MeasureTheory Set Metric Filter

universe u v

namespace ThermalCrystals.Ground

private theorem residual_zero_of_continuous_bound {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} {bound : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hb : Continuous bound) (h0 : bound 0 = 0)
    (hle : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball 0 r),
      ‖f x‖ ≤ bound x) : f 0 = 0 := by
  have h := Measure.eqOn_open_of_ae_eq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun x => max ‖f x‖ (bound x)) (g := bound)
    (hle.mono fun x hx => max_eq_right hx) isOpen_ball (hf.norm.max hb).continuousOn hb.continuousOn
  have he : max ‖f 0‖ (bound 0) = bound 0 := h (mem_ball_self hr)
  exact norm_eq_zero.mp (le_antisymm ((max_eq_right_iff.mp he).trans_eq h0) (norm_nonneg _))

private theorem unitRadialDrift_coord_norm_le (d : ℕ) (X : PartialWaveSpace d)
    (i : Fin (2 * d + 3)) : ‖unitRadialDrift d X i‖ ≤ 1 := by
  apply (PiLp.norm_apply_le (unitRadialDrift d X) i).trans
  by_cases hX : X = 0
  · simp [hX, unitRadialDrift]
  · rw [unitRadialDrift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg X)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX)]

local notation "Slice" H:max => Lp H 2 (volume : Measure Phys)

/-- Evaluate a frozen-in-`X` receiver row at `X = 0`. `A` is the tested
receiver operator (including any constant kinetic shift assigned to that side),
`B` the tested exterior form, and `F` the kinetic source test. The three
mixed jets are the orders supplied by the lifted-mode jet bound and (G2). The source on the axis
is the `G2` trace plus one half of the lifted Laplacian trace. -/
theorem twoHoleTheoremM_axis_row (d : ℕ) {r : ℝ} (hr : 0 < r) (κ : ℝ)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    {Q : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [InnerProductSpace ℝ Q]
    [IsScalarTower ℝ ℂ Q] [CompleteSpace Q]
    (J_U J_G : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K)
    (J_Q : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → Q)
    (hU : IsMixedSobolevJet (d + 4) 2 J_U) (hG : IsMixedSobolevJet (d + 2) 2 J_G)
    (hQ : IsMixedSobolevJet (d + 3) 2 J_Q)
    (even : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      J_U [] [] (-z.1, z.2) = J_U [] [] z)
    (A F : Slice K →L[ℝ] ℂ) (B : Slice Q →L[ℝ] ℂ)
    (row : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 r),
      A (mixedSlice (J_U [] []) X) + B (mixedSlice (J_Q [] []) X) =
        F (mixedSlice (J_G [] []) X + (1 / 2 : ℝ) • ∑ i, mixedSlice (J_U [i, i] []) X) -
          κ • ∑ i, unitRadialDrift d X i • F (mixedSlice (J_U [i] []) X)) :
    A (mixedTrace J_U [] 0) + B (mixedTrace J_Q [] 0) =
      F (mixedTrace J_G [] 0 + (1 / 2 : ℝ) •
        ∑ i, mixedTrace (fun w v => J_U (w ++ [i, i]) v) [] 0) := by
  let U := mixedTrace J_U []
  let G := mixedTrace J_G []
  let V := mixedTrace J_Q []
  let D (i : Fin (2 * d + 3)) := mixedTrace (fun w v => J_U (w ++ [i]) v) []
  let L (i : Fin (2 * d + 3)) := mixedTrace (fun w v => J_U (w ++ [i, i]) v) []
  have hD (i : Fin (2 * d + 3)) : IsMixedSobolevJet (d + 3) 2
      (fun w v => J_U (w ++ [i]) v) := hU.shiftX [i] (d + 3) (by simp)
  have hL (i : Fin (2 * d + 3)) : IsMixedSobolevJet (d + 2) 2
      (fun w v => J_U (w ++ [i, i]) v) := hU.shiftX [i, i] (d + 2) (by simp)
  have bu : 2 * d + 3 < 2 * (d + 4) := by omega
  have bg : 2 * d + 3 < 2 * (d + 2) := by omega
  have bq : 2 * d + 3 < 2 * (d + 3) := by omega
  have hnil : ([] : List (Fin 3)).length ≤ 2 := by simp
  have hu : Continuous U := continuous_mixedTrace bu hU hnil
  have hg : Continuous G := continuous_mixedTrace bg hG hnil
  have hv : Continuous V := continuous_mixedTrace bq hQ hnil
  have hd (i : Fin (2 * d + 3)) : Continuous (D i) := continuous_mixedTrace bq (hD i) hnil
  have hl (i : Fin (2 * d + 3)) : Continuous (L i) := continuous_mixedTrace bg (hL i) hnil
  have hdz (i : Fin (2 * d + 3)) : D i 0 = 0 :=
    mixed_even_trace (2 * d + 3) 3 (d + 4) 2 (by omega) K J_U hU even i [] hnil
  let f := fun X => A (U X) + B (V X) - F (G X + (1 / 2 : ℝ) • ∑ i, L i X)
  let E := fun X => ‖κ‖ * ∑ i, ‖F (D i X)‖
  have hsum : Continuous (fun X => ∑ i, L i X) := continuous_finsetSum Finset.univ fun i _ => hl i
  have hhalf : Continuous (fun X => (1 / 2 : ℝ) • ∑ i, L i X) :=
    (continuous_const_smul (1 / 2 : ℝ)).comp hsum
  have hf : Continuous f :=
    ((A.continuous.comp hu).add (B.continuous.comp hv)).sub
      (F.continuous.comp (hg.add hhalf))
  have hE : Continuous E :=
    (continuous_finsetSum Finset.univ fun i _ => (F.continuous.comp (hd i)).norm).const_mul ‖κ‖
  have hE0 : E 0 = 0 := by simp [E, hdz]
  have aD : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)),
      ∀ i, D i X = mixedSlice (J_U [i] []) X :=
    ae_all_iff.mpr fun i => mixedTrace_ae_eq_mixedSlice bq (hD i) hnil
  have aL : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)),
      ∀ i, L i X = mixedSlice (J_U [i, i] []) X :=
    ae_all_iff.mpr fun i => mixedTrace_ae_eq_mixedSlice bg (hL i) hnil
  have hbound : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 r),
      ‖f X‖ ≤ E X := by
    filter_upwards [row, ae_restrict_of_ae aD, ae_restrict_of_ae aL,
      ae_restrict_of_ae (mixedTrace_ae_eq_mixedSlice bu hU hnil),
      ae_restrict_of_ae (mixedTrace_ae_eq_mixedSlice bg hG hnil),
      ae_restrict_of_ae (mixedTrace_ae_eq_mixedSlice bq hQ hnil)] with X hx xd xl xu xg xq
    have he : f X = -(κ • ∑ i, unitRadialDrift d X i • F (D i X)) := by
      change A (U X) + B (V X) - F (G X + (1 / 2 : ℝ) • ∑ i, L i X) = _
      simp only [show U X = _ from xu, show G X = _ from xg, show V X = _ from xq, xd, xl]
      rw [hx]
      abel
    rw [he, norm_neg, norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg κ)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (unitRadialDrift_coord_norm_le d X i)
  exact sub_eq_zero.mp (residual_zero_of_continuous_bound hr hf hE hE0 hbound)

end ThermalCrystals.Ground
