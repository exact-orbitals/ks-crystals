module

public import ThermalCrystals.Ground.FirstTagSourcePair
public import ThermalCrystals.Ground.FirstTagSourceTaylor

/-!
# Bounds for the interaction of the two tags

Let `L` have bounded derivatives on a ball about `v₀`. Then the Taylor coefficients at zero of `x
↦ L (v₀ + y - x) - L (v₀ + y)` are bounded, and so are its derivatives, for all `y` in a smaller
ball.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground

section
variable {L : Phys → ℝ} {v₀ : Phys} {ρ CL : ℝ}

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

theorem pairTaylor_deriv_le {N : ℕ} (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ (N + 1) L w)
    (hb : ∀ w ∈ ball v₀ ρ, ‖iteratedFDeriv ℝ (N + 1) L w‖ ≤ CL)
    (hρ : ρx + ρy ≤ ρ) {y : Phys} (hy : ‖y‖ < ρy) {x : Phys} (hx : x ∈ ball (0 : Phys) ρx) :
    ‖iteratedFDeriv ℝ (N + 1) (pairDifferenceFn L (v₀ + y)) x‖ ≤ CL :=
  (norm_iteratedFDeriv_pairDifferenceFn_le (Nat.succ_ne_zero N)
    (hL _ (mem_ball_pair hρ hx hy))).trans (hb _ (mem_ball_pair hρ hx hy))

/-- The Taylor coefficient of the change of the interaction. -/
def pairCoeff (L : Phys → ℝ) (v₀ y : Phys) (j : ℕ) (ι : Fin j → Fin 3) : ℝ :=
  iteratedFDeriv ℝ j (pairDifferenceFn L (v₀ + y)) 0 (unitVecs ι)

theorem pairCoeff_eq {j : ℕ} (hj : j ≠ 0) {y : Phys} (h : ContDiffAt ℝ j L (v₀ + y))
    (ι : Fin j → Fin 3) :
    pairCoeff L v₀ y j ι = (-1) ^ j * iteratedFDeriv ℝ j L (v₀ + y) (unitVecs ι) :=
  iteratedFDeriv_pairDifferenceFn_zero hj h ι

theorem pairCoeff_le {j : ℕ} (hj : j ≠ 0) (hL : ∀ w ∈ ball v₀ ρ, ContDiffAt ℝ j L w)
    (hb : ∀ w ∈ ball v₀ ρ, ‖iteratedFDeriv ℝ j L w‖ ≤ CL) {y : Phys} (hy : ‖y‖ < ρ)
    (ι : Fin j → Fin 3) : |pairCoeff L v₀ y j ι| ≤ CL := by
  have hw : v₀ + y ∈ ball v₀ ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy
  rw [pairCoeff_eq hj (hL _ hw), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (norm_apply_unitVecs_le _ ι).trans (hb _ hw)

end

end ThermalCrystals.Ground
