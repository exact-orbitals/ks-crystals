import ThermalCrystals.Ground.TheoremJBSourceTaylor
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Theorem J (R-split): the Hessian multiplier of the second tag

For `f : Phys → ℝ` that is `C³` on a ball `B(0, r)` with `‖D³ f‖ ≤ C` there and `f(0) = 0`,
the Hessian `D²f(0)` is recovered as a limit of symmetric second difference quotients along the
sequence of steps `h_m = (m + 1)⁻¹`. For a family `u : Phys → ColumnIndex' n → ℝ` this gives a
measurable Hessian multiplier `H_{a a'}(p)` without any measurable choice of derivatives:

* `taylorPolyAt_two_zero`: `T₂ f(0)[y] = Df(0)[y] + D²f(0)[y, y]/2` when `f(0) = 0`;
* `taylor_two_le`: the second-order Taylor remainder at `0` is at most `C ‖y‖³` on the ball;
* `diagQuot`, `tendsto_diagQuot`: the quotients `(m + 1)² (f(h_m v) + f(−h_m v))` tend to
  `D²f(0)[v, v]`;
* `bilin_diag_eq_sum`: `A[x, x] = Σ_{a, a'} x_a x_{a'} A[e_a, e_{a'}]` for a bilinear `A` on `ℝ³`;
* `diagLim`, `hessMult`: the limits of the quotients and the polarized Hessian multiplier
  `H_{a a'} = (L(e_a + e_{a'}) − L(e_a) − L(e_{a'}))/2`;
* `measurable_diagLim`, `measurable_hessMult`: both are measurable in `p`;
* `hessMult_eq`: `H_{a a'}(p) = (D²u_p(0)[e_a, e_{a'}] + D²u_p(0)[e_{a'}, e_a])/2`;
* `abs_hessMult_le`: `|H_{a a'}(p)| ≤ C` when `‖D²u_p(0)‖ ≤ C`;
* `sum_hessMult`: `Σ_{a, a'} y_a y_{a'} H_{a a'}(p) = D²u_p(0)[y, y]`;
* `fderiv_eq_sum`: `Df(0)[y] = Σ_a y_a Df(0)[e_a]`;
* `taylor_two_rem`: `|u_p(y) − Σ_a y_a ∂_a u_p(0) − Σ_{a, a'} y_a y_{a'} H_{a a'}(p)/2| ≤ C ‖y‖³`.
-/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Nat

namespace ThermalCrystals.Ground

/-- **The second-order Taylor polynomial at `0`** of a function vanishing at `0`. -/
theorem taylorPolyAt_two_zero (f : Phys → ℝ) (hf0 : f 0 = 0) (y : Phys) :
    taylorPolyAt f 2 0 y = fderiv ℝ f 0 y + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f 0 (fun _ => y) := by
  simp only [taylorPolyAt, Finset.sum_range_succ, Finset.sum_range_zero, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, hf0, smul_eq_mul]
  norm_num

section Taylor
variable {f : Phys → ℝ} {r C : ℝ}

/-- **Second-order Taylor remainder at `0`.** -/
theorem taylor_two_le (hf : ContDiffOn ℝ 3 f (ball 0 r))
    (hb : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 f y‖ ≤ C) (hf0 : f 0 = 0)
    {x : Phys} (hx : x ∈ ball (0 : Phys) r) :
    |f x - (fderiv ℝ f 0 x + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f 0 (fun _ => x))| ≤
      C * ‖x‖ ^ 3 := by
  rw [← taylorPolyAt_two_zero f hf0]
  exact taylor_remainder_ball_le (N := 2) hf hb hx

/-- A `2`-multilinear map on the diagonal is quadratic under scaling. -/
theorem multilinear_two_diag_smul (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phys) ℝ)
    (c : ℝ) (v : Phys) : A (fun _ => c • v) = c ^ 2 * A (fun _ => v) := by
  have h := A.map_smul_univ (fun _ => c) (fun _ => v)
  simpa [Finset.prod_const] using h

private theorem taylor_two_smul_le (hf : ContDiffOn ℝ 3 f (ball 0 r))
    (hb : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 f y‖ ≤ C) (hf0 : f 0 = 0)
    {c : ℝ} {v : Phys} (hcv : c • v ∈ ball (0 : Phys) r) :
    |f (c • v) - (c * fderiv ℝ f 0 v + (1 / 2 : ℝ) * c ^ 2 * iteratedFDeriv ℝ 2 f 0 (fun _ => v))|
      ≤ C * (|c| ^ 3 * ‖v‖ ^ 3) := by
  have h := taylor_two_le hf hb hf0 hcv
  rw [(fderiv ℝ f 0).map_smul c v, smul_eq_mul, multilinear_two_diag_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, ← mul_assoc (1 / 2 : ℝ)] at h
  exact h

/-- The symmetric second difference quotient with step `(m + 1)⁻¹` along `v`. -/
def diagQuot (f : Phys → ℝ) (v : Phys) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ 2 * (f (((m : ℝ) + 1)⁻¹ • v) + f (-(((m : ℝ) + 1)⁻¹ • v)))

/-- **The second difference quotients converge to the Hessian on the diagonal.** -/
theorem tendsto_diagQuot (hr : 0 < r) (hf : ContDiffOn ℝ 3 f (ball 0 r))
    (hb : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 f y‖ ≤ C) (hf0 : f 0 = 0) (v : Phys) :
    Tendsto (diagQuot f v) atTop (𝓝 (iteratedFDeriv ℝ 2 f 0 (fun _ => v))) := by
  set Q := iteratedFDeriv ℝ 2 f 0 (fun _ => v)
  set L := fderiv ℝ f 0 v
  have hh : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hev : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1)⁻¹ * ‖v‖ < r := by
    have h := hh.mul_const ‖v‖
    rw [zero_mul] at h
    exact h.eventually (gt_mem_nhds hr)
  have hlim : Tendsto (fun m : ℕ => 2 * C * ‖v‖ ^ 3 * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h := hh.const_mul (2 * C * ‖v‖ ^ 3)
    rwa [mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hev] with m hm
  set h := ((m : ℝ) + 1)⁻¹ with hh_def
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have hh0 : 0 < h := inv_pos.2 hpos
  have hm2 : ((m : ℝ) + 1) ^ 2 * h ^ 2 = 1 := by
    rw [hh_def, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow]
  have h1 : h • v ∈ ball (0 : Phys) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hh0]; exact hm
  have h2 : (-h) • v ∈ ball (0 : Phys) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh0]; exact hm
  have b1 := taylor_two_smul_le hf hb hf0 h1
  have b2 := taylor_two_smul_le hf hb hf0 h2
  rw [abs_of_pos hh0] at b1
  rw [abs_neg, abs_of_pos hh0, neg_smul] at b2
  have key : diagQuot f v m - Q = ((m : ℝ) + 1) ^ 2 *
      ((f (h • v) - (h * L + (1 / 2 : ℝ) * h ^ 2 * Q)) +
        (f (-(h • v)) - (-h * L + (1 / 2 : ℝ) * (-h) ^ 2 * Q))) := by
    simp only [diagQuot]
    linear_combination Q * hm2
  rw [Real.norm_eq_abs, key, abs_mul, abs_of_pos (by positivity)]
  calc ((m : ℝ) + 1) ^ 2 * |(f (h • v) - (h * L + (1 / 2 : ℝ) * h ^ 2 * Q)) +
        (f (-(h • v)) - (-h * L + (1 / 2 : ℝ) * (-h) ^ 2 * Q))|
      ≤ ((m : ℝ) + 1) ^ 2 * (C * (h ^ 3 * ‖v‖ ^ 3) + C * (h ^ 3 * ‖v‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add b1 b2)) (by positivity)
    _ = 2 * C * ‖v‖ ^ 3 * h := by linear_combination (2 * C * ‖v‖ ^ 3 * h) * hm2

end Taylor

/-- **A bilinear form on `ℝ³` on the diagonal in coordinates.** -/
theorem bilin_diag_eq_sum (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phys) ℝ)
    (x : Phys) :
    A (fun _ => x) = ∑ a : Fin 3, ∑ a' : Fin 3,
      x a * x a' * A ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single a' (1 : ℝ)] := by
  rw [multilinear_apply_diag_eq_sum, ← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Fin.prod_univ_two, smul_eq_mul]
  congr 1
  congr 1
  funext t
  fin_cases t <;> rfl

/-- The first derivative at `0` in coordinates. -/
theorem fderiv_eq_sum (f : Phys → ℝ) (y : Phys) :
    fderiv ℝ f 0 y = ∑ a : Fin 3, y a * fderiv ℝ f 0 (EuclideanSpace.single a (1 : ℝ)) := by
  have hy : y = ∑ i : Fin 3, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

section Family
variable {n : ℕ}

/-- The limit of the second difference quotients of the family along `v`. -/
def diagLim (u : Phys → ColumnIndex' n → ℝ) (v : Phys) (p : ColumnIndex' n) : ℝ :=
  limUnder atTop (fun m => diagQuot (fun y => u y p) v m)

/-- **The Hessian multiplier** `H_{a a'} = (L(e_a + e_{a'}) − L(e_a) − L(e_{a'}))/2`. -/
def hessMult (u : Phys → ColumnIndex' n → ℝ) (a a' : Fin 3) (p : ColumnIndex' n) : ℝ :=
  (1 / 2 : ℝ) * (diagLim u (EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single a' 1) p -
    diagLim u (EuclideanSpace.single a 1) p - diagLim u (EuclideanSpace.single a' 1) p)

theorem measurable_diagQuot {u : Phys → ColumnIndex' n → ℝ} (hu : ∀ y, Measurable (u y))
    (v : Phys) (m : ℕ) : Measurable fun p => diagQuot (fun y => u y p) v m := by
  unfold diagQuot
  exact measurable_const.mul ((hu _).add (hu _))

theorem measurable_diagLim {u : Phys → ColumnIndex' n → ℝ} (hu : ∀ y, Measurable (u y))
    (v : Phys) : Measurable (diagLim u v) :=
  (StronglyMeasurable.limUnder (l := atTop)
    fun m => (measurable_diagQuot hu v m).stronglyMeasurable).measurable

/-- **The Hessian multiplier is measurable.** -/
theorem measurable_hessMult {u : Phys → ColumnIndex' n → ℝ} (hu : ∀ y, Measurable (u y))
    (a a' : Fin 3) : Measurable (hessMult u a a') := by
  unfold hessMult
  exact measurable_const.mul (((measurable_diagLim hu _).sub (measurable_diagLim hu _)).sub
    (measurable_diagLim hu _))

variable {u : Phys → ColumnIndex' n → ℝ} {p : ColumnIndex' n} {r C : ℝ}

theorem diagLim_eq (hr : 0 < r) (hfp : ContDiffOn ℝ 3 (fun y => u y p) (ball 0 r))
    (hbp : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 (fun y => u y p) y‖ ≤ C)
    (h0 : u 0 p = 0) (v : Phys) :
    diagLim u v p = iteratedFDeriv ℝ 2 (fun y => u y p) 0 (fun _ => v) :=
  (tendsto_diagQuot hr hfp hbp h0 v).limUnder_eq

/-- **The Hessian multiplier is the symmetrized Hessian entry.** -/
theorem hessMult_eq (hr : 0 < r) (hfp : ContDiffOn ℝ 3 (fun y => u y p) (ball 0 r))
    (hbp : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 (fun y => u y p) y‖ ≤ C)
    (h0 : u 0 p = 0) (a a' : Fin 3) :
    hessMult u a a' p = (1 / 2 : ℝ) *
      (iteratedFDeriv ℝ 2 (fun y => u y p) 0
          ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single a' (1 : ℝ)] +
        iteratedFDeriv ℝ 2 (fun y => u y p) 0
          ![EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single a (1 : ℝ)]) := by
  unfold hessMult
  rw [diagLim_eq hr hfp hbp h0, diagLim_eq hr hfp hbp h0, diagLim_eq hr hfp hbp h0,
    bilin_diag_eq_sum, bilin_diag_eq_sum, bilin_diag_eq_sum]
  simp [PiLp.single_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- **The Hessian multiplier is bounded by the Hessian norm.** -/
theorem abs_hessMult_le (hr : 0 < r) (hfp : ContDiffOn ℝ 3 (fun y => u y p) (ball 0 r))
    (hbp : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 (fun y => u y p) y‖ ≤ C)
    (h0 : u 0 p = 0) (hb2 : ‖iteratedFDeriv ℝ 2 (fun y => u y p) 0‖ ≤ C) (a a' : Fin 3) :
    |hessMult u a a' p| ≤ C := by
  rw [hessMult_eq hr hfp hbp h0]
  set D := iteratedFDeriv ℝ 2 (fun y => u y p) 0
  have hD : ∀ i j : Fin 3,
      |D ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]| ≤ C := by
    intro i j
    have h := D.le_opNorm ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]
    rw [Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.norm_single, norm_one, mul_one] at h
    rw [← Real.norm_eq_abs]
    exact h.trans hb2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h := abs_add_le (D ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single a' (1 : ℝ)])
    (D ![EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single a (1 : ℝ)])
  linarith [hD a a', hD a' a]

/-- **The Hessian multiplier reproduces the Hessian on the diagonal.** -/
theorem sum_hessMult (hr : 0 < r) (hfp : ContDiffOn ℝ 3 (fun y => u y p) (ball 0 r))
    (hbp : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 (fun y => u y p) y‖ ≤ C)
    (h0 : u 0 p = 0) (y : Phys) :
    ∑ a, ∑ a', y a * y a' * hessMult u a a' p =
      iteratedFDeriv ℝ 2 (fun y => u y p) 0 (fun _ => y) := by
  simp only [hessMult_eq hr hfp hbp h0]
  rw [bilin_diag_eq_sum]
  set M : Fin 3 → Fin 3 → ℝ := fun a a' => iteratedFDeriv ℝ 2 (fun y => u y p) 0
    ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single a' (1 : ℝ)] with hM
  have hs : ∑ a, ∑ a', y a * y a' * M a' a = ∑ a, ∑ a', y a * y a' * M a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e : ∀ a a', y a * y a' * ((1 / 2 : ℝ) * (M a a' + M a' a)) =
      (1 / 2 : ℝ) * (y a * y a' * M a a') + (1 / 2 : ℝ) * (y a * y a' * M a' a) := by
    intros; ring
  show ∑ a, ∑ a', y a * y a' * ((1 / 2 : ℝ) * (M a a' + M a' a)) = ∑ a, ∑ a', y a * y a' * M a a'
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  ring

/-- **The second-order Taylor split with the Hessian multiplier.** -/
theorem taylor_two_rem (hr : 0 < r) (hfp : ContDiffOn ℝ 3 (fun y => u y p) (ball 0 r))
    (hbp : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 3 (fun y => u y p) y‖ ≤ C)
    (h0 : u 0 p = 0) {y : Phys} (hy : y ∈ ball (0 : Phys) r) :
    |u y p - (∑ a, y a * fderiv ℝ (fun y => u y p) 0 (EuclideanSpace.single a (1 : ℝ))) -
      (1 / 2 : ℝ) * ∑ a, ∑ a', y a * y a' * hessMult u a a' p| ≤ C * ‖y‖ ^ 3 := by
  have h := taylor_two_le hfp hbp h0 hy
  rw [← sum_hessMult hr hfp hbp h0 y, fderiv_eq_sum] at h
  rw [sub_sub]
  exact h

end Family

end ThermalCrystals.Ground
