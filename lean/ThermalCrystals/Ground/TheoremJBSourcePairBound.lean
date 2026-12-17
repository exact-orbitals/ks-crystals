import ThermalCrystals.Ground.TheoremJBSourcePair
import ThermalCrystals.Ground.TheoremJBSourceTaylor

/-!
# Theorem J (R-inst-B): bounds for the pair Taylor functions

Let `L` be `C^{N+2}` on a ball `B(v₀, ρ)` with derivatives of order `≤ N + 2` bounded by `C_L`
(the lifted supercell Green function near `R − c`, by (C6-pair)). For `P_y = pairTaylorFn L (v₀ + y)`:

* `pairTaylor_contDiffOn`, `pairTaylor_deriv_le`: `P_y` is `C^{N+1}` on `B(0, ρ_x)` with
  `‖D^{N+1} P_y‖ ≤ C_L`, for `‖y‖ < ρ_y`, `ρ_x + ρ_y ≤ ρ`;
* `pairTaylor_deriv_sub_le`: `‖D^{N+1} P_y(x) − D^{N+1} P_{y'}(x)‖ ≤ C_L ‖y − y'‖`;
* `pairCoeff_le`, `pairCoeff_sub_le`: the Taylor coefficients `c_{jι}(y) = D^j P_y(0)[e_ι]`,
  `1 ≤ j ≤ N + 1`, are bounded by `C_L` and `C_L`-Lipschitz in `y`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground

section
variable {L : Phys → ℝ} {v₀ : Phys} {ρ CL : ℝ}

/-- **Mean value inequality for an iterated derivative on a ball.** -/
theorem iteratedFDeriv_sub_le_of_ball {m : ℕ}
    (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ (m + 1) L w)
    (hb : ∀ w ∈ ball v₀ ρ, ‖iteratedFDeriv ℝ (m + 1) L w‖ ≤ CL) {w w' : Phys}
    (hw : w ∈ ball v₀ ρ) (hw' : w' ∈ ball v₀ ρ) :
    ‖iteratedFDeriv ℝ m L w - iteratedFDeriv ℝ m L w'‖ ≤ CL * ‖w - w'‖ := by
  have hd : ∀ x ∈ ball v₀ ρ, DifferentiableAt ℝ (iteratedFDeriv ℝ m L) x := fun x hx =>
    (hL x hx).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
  have hb' : ∀ x ∈ ball v₀ ρ, ‖fderiv ℝ (iteratedFDeriv ℝ m L) x‖ ≤ CL := fun x hx => by
    rw [norm_fderiv_iteratedFDeriv]; exact hb x hx
  exact (convex_ball v₀ ρ).norm_image_sub_le_of_norm_fderiv_le hd hb' hw' hw

theorem norm_apply_unitVecs_le {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Phys) ℝ)
    (ι : Fin j → Fin 3) : |T (unitVecs ι)| ≤ ‖T‖ := by
  have h := T.le_opNorm (unitVecs ι)
  have hu : ∀ t, ‖unitVecs ι t‖ = 1 := fun t => by simp [unitVecs]
  simp only [hu, Finset.prod_const_one, mul_one] at h
  rwa [← Real.norm_eq_abs]

variable {ρx ρy : ℝ}

theorem mem_ball_pair (hρ : ρx + ρy ≤ ρ) {x y : Phys} (hx : x ∈ ball (0 : Phys) ρx)
    (hy : ‖y‖ < ρy) : v₀ + y - x ∈ ball v₀ ρ := by
  rw [mem_ball, dist_eq_norm, show v₀ + y - x - v₀ = y - x by abel]
  rw [mem_ball_zero_iff] at hx
  calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
    _ < ρy + ρx := add_lt_add hy hx
    _ ≤ ρ := by linarith

/-- **The pair Taylor function is `C^{N+1}` on the small ball.** -/
theorem pairTaylor_contDiffOn {N : ℕ} (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ (N + 1) L w)
    (hρ : ρx + ρy ≤ ρ) {y : Phys} (hy : ‖y‖ < ρy) :
    ContDiffOn ℝ (N + 1) (pairTaylorFn L (v₀ + y)) (ball 0 ρx) := fun x hx =>
  (contDiffAt_pairTaylorFn (hL _ (mem_ball_pair hρ hx hy))).contDiffWithinAt

theorem pairTaylor_deriv_le {N : ℕ} (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ (N + 1) L w)
    (hb : ∀ w ∈ ball v₀ ρ, ‖iteratedFDeriv ℝ (N + 1) L w‖ ≤ CL)
    (hρ : ρx + ρy ≤ ρ) {y : Phys} (hy : ‖y‖ < ρy) {x : Phys} (hx : x ∈ ball (0 : Phys) ρx) :
    ‖iteratedFDeriv ℝ (N + 1) (pairTaylorFn L (v₀ + y)) x‖ ≤ CL :=
  (norm_iteratedFDeriv_pairTaylorFn_le (Nat.succ_ne_zero N)
    (hL _ (mem_ball_pair hρ hx hy))).trans (hb _ (mem_ball_pair hρ hx hy))

theorem pairTaylor_deriv_sub_le {N : ℕ} (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ (N + 2) L w)
    (hb : ∀ w ∈ ball v₀ ρ, ‖iteratedFDeriv ℝ (N + 2) L w‖ ≤ CL)
    (hρ : ρx + ρy ≤ ρ) {y y' : Phys} (hy : ‖y‖ < ρy) (hy' : ‖y'‖ < ρy) {x : Phys}
    (hx : x ∈ ball (0 : Phys) ρx) :
    ‖iteratedFDeriv ℝ (N + 1) (pairTaylorFn L (v₀ + y)) x -
      iteratedFDeriv ℝ (N + 1) (pairTaylorFn L (v₀ + y')) x‖ ≤ CL * ‖y - y'‖ := by
  have hL1 : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ (N + 1) L w := fun w hw =>
    (hL w hw).of_le (by exact_mod_cast Nat.le_succ (N + 1))
  refine (norm_iteratedFDeriv_pairTaylorFn_sub_le (Nat.succ_ne_zero N)
    (hL1 _ (mem_ball_pair hρ hx hy)) (hL1 _ (mem_ball_pair hρ hx hy'))).trans ?_
  have := iteratedFDeriv_sub_le_of_ball (m := N + 1) (hL := hL) hb (mem_ball_pair hρ hx hy)
    (mem_ball_pair hρ hx hy')
  refine this.trans (le_of_eq ?_)
  congr 1
  rw [show v₀ + y - x - (v₀ + y' - x) = y - y' by abel]

/-- The pair Taylor coefficient. -/
def pairCoeff (L : Phys → ℝ) (v₀ y : Phys) (j : ℕ) (ι : Fin j → Fin 3) : ℝ :=
  iteratedFDeriv ℝ j (pairTaylorFn L (v₀ + y)) 0 (unitVecs ι)

theorem pairCoeff_eq {j : ℕ} (hj : j ≠ 0) {y : Phys} (h : ContDiffAt ℝ j L (v₀ + y))
    (ι : Fin j → Fin 3) :
    pairCoeff L v₀ y j ι = (-1) ^ j * iteratedFDeriv ℝ j L (v₀ + y) (unitVecs ι) :=
  iteratedFDeriv_pairTaylorFn_zero hj h ι

theorem pairCoeff_le {j : ℕ} (hj : j ≠ 0) (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ j L w)
    (hb : ∀ w ∈ ball v₀ ρ, ‖iteratedFDeriv ℝ j L w‖ ≤ CL) {y : Phys} (hy : ‖y‖ < ρ)
    (ι : Fin j → Fin 3) : |pairCoeff L v₀ y j ι| ≤ CL := by
  have hw : v₀ + y ∈ ball v₀ ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy
  rw [pairCoeff_eq hj (hL _ hw), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (norm_apply_unitVecs_le _ ι).trans (hb _ hw)

theorem pairCoeff_sub_le {j : ℕ} (hj : j ≠ 0) (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ (j + 1) L w)
    (hb : ∀ w ∈ ball v₀ ρ, ‖iteratedFDeriv ℝ (j + 1) L w‖ ≤ CL) {y y' : Phys} (hy : ‖y‖ < ρ)
    (hy' : ‖y'‖ < ρ) (ι : Fin j → Fin 3) :
    |pairCoeff L v₀ y j ι - pairCoeff L v₀ y' j ι| ≤ CL * ‖y - y'‖ := by
  have hw : v₀ + y ∈ ball v₀ ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy
  have hw' : v₀ + y' ∈ ball v₀ ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy'
  have hLj : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ j L w := fun w hw =>
    (hL w hw).of_le (by exact_mod_cast Nat.le_succ j)
  rw [pairCoeff_eq hj (hLj _ hw), pairCoeff_eq hj (hLj _ hw'), ← mul_sub, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  have e : iteratedFDeriv ℝ j L (v₀ + y) (unitVecs ι) - iteratedFDeriv ℝ j L (v₀ + y') (unitVecs ι) =
      (iteratedFDeriv ℝ j L (v₀ + y) - iteratedFDeriv ℝ j L (v₀ + y')) (unitVecs ι) := rfl
  rw [e]
  refine (norm_apply_unitVecs_le _ ι).trans ?_
  refine (iteratedFDeriv_sub_le_of_ball hL hb hw hw').trans (le_of_eq ?_)
  rw [show v₀ + y - (v₀ + y') = y - y' by abel]

end

end ThermalCrystals.Ground
