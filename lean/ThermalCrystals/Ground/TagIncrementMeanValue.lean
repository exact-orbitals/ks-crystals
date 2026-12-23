module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ThermalCrystals.Defs

/-! # All derivative orders from the top order and the centre coefficients

A function that is `C^K` on a ball of radius at most one, with its `K`-th derivative bounded on
the ball and its lower derivatives bounded at the centre, has every derivative of order at most
`K` bounded on the ball. The proof is the mean value inequality, applied from the top order down.
The bound depends only on the two input bounds and on `K`. -/

@[expose] public noncomputable section
open Set Metric
namespace ThermalCrystals.Ground

/-- **Mean value induction.** On `ball 0 r` with `r ≤ 1`: if `‖D^K u‖ ≤ B` on the ball and
`‖D^k u(0)‖ ≤ b` for every `k < K`, then `‖D^k u‖ ≤ K b + B` on the ball for every `k ≤ K`. -/
theorem norm_iteratedFDeriv_le_of_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {r : ℝ} {K : ℕ} (hr : r ≤ 1) (hu : ContDiffOn ℝ K u (ball 0 r))
    {b B : ℝ} (hb0 : 0 ≤ b) (hb : ∀ k < K, ‖iteratedFDeriv ℝ k u 0‖ ≤ b)
    (hB : ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ K u x‖ ≤ B) :
    ∀ k ≤ K, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ k u x‖ ≤ K * b + B := by
  set s := ball (0 : E) r with hs_def
  have hs : IsOpen s := isOpen_ball
  have us : UniqueDiffOn ℝ s := hs.uniqueDiffOn
  have within (k : ℕ) {x : E} (hx : x ∈ s) :
      iteratedFDerivWithin ℝ k u s x = iteratedFDeriv ℝ k u x :=
    iteratedFDerivWithin_of_isOpen k hs hx
  have step : ∀ i ≤ K, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ (K - i) u s x‖ ≤ i * b + B := by
    intro i
    induction i with
    | zero =>
      intro _ x hx
      rw [Nat.sub_zero, within K hx]
      simpa using hB x hx
    | succ i ih =>
      intro hi x hx
      have hr0 : 0 < r := by
        have := mem_ball_zero_iff.mp hx
        exact (norm_nonneg x).trans_lt this
      have h0 : (0 : E) ∈ s := mem_ball_self hr0
      set m := K - (i + 1) with hm
      have hm1 : m + 1 = K - i := by omega
      have hmK : m < K := by omega
      have diff : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m u s) s :=
        hu.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hmK) us
      have bound : ∀ y ∈ s, ‖fderivWithin ℝ (iteratedFDerivWithin ℝ m u s) s y‖ ≤ i * b + B := by
        intro y hy
        rw [norm_fderivWithin_iteratedFDerivWithin, hm1]
        exact ih (by omega) y hy
      have mv := (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderivWithin_le diff bound h0 hx
      have hx1 : ‖x - 0‖ ≤ 1 := by
        rw [sub_zero]
        exact (mem_ball_zero_iff.mp hx).le.trans hr
      have hib : 0 ≤ (i : ℝ) * b + B := by
        have := (norm_nonneg _).trans (ih (by omega) x hx)
        exact this
      have c0 : ‖iteratedFDerivWithin ℝ m u s 0‖ ≤ b := by
        rw [within m h0]
        exact hb m hmK
      calc ‖iteratedFDerivWithin ℝ m u s x‖
          ≤ ‖iteratedFDerivWithin ℝ m u s x - iteratedFDerivWithin ℝ m u s 0‖ +
              ‖iteratedFDerivWithin ℝ m u s 0‖ := norm_le_norm_sub_add _ _
        _ ≤ (i * b + B) * 1 + b := by
            gcongr
            exact mv.trans (mul_le_mul_of_nonneg_left hx1 hib)
        _ = ((i + 1 : ℕ) : ℝ) * b + B := by push_cast; ring
  intro k hk x hx
  have h := step (K - k) (Nat.sub_le K k) x hx
  rw [Nat.sub_sub_self hk, within k hx] at h
  refine h.trans ?_
  have : ((K - k : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K k
  nlinarith

end ThermalCrystals.Ground
