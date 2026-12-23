module

public import ThermalCrystals.Ground.HarmonicMonomialCoupling

/-!
# The Taylor polynomial at zero in coordinates

The Taylor polynomial of a function on `ℝ³` at zero as a sum of monomials, and the bound of the
remainder on a ball about zero.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat
namespace ThermalCrystals.Ground

/-- The coordinate unit vectors of a multi-index. -/
def unitVecs {j : ℕ} (ι : Fin j → Fin 3) : Fin j → Phys :=
  fun t => EuclideanSpace.single (ι t) (1 : ℝ)

/-- **The Taylor polynomial at `0` in coordinates.** -/
theorem taylorPolyAt_zero_eq_sum (f : Phys → ℝ) (N : ℕ) (x : Phys) :
    taylorPolyAt f N 0 x = ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
      ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * iteratedFDeriv ℝ j f 0 (unitVecs ι) := by
  unfold taylorPolyAt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multilinear_apply_diag_eq_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [smul_eq_mul]
  show _ = ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * iteratedFDeriv ℝ j f 0 (unitVecs ι)
  unfold unitVecs
  ring

private theorem segment_mem {ρ : ℝ} {x : Phys} (hx : x ∈ ball (0 : Phys) ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (0 : Phys) + t • x ∈ ball (0 : Phys) ρ := by
  rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (mem_ball_zero_iff.1 hx)

/-- Taylor remainder bound on a ball centred at `0`. -/
theorem taylor_remainder_ball_le {f : Phys → ℝ} {N : ℕ} {ρ C : ℝ}
    (hf : ContDiffOn ℝ (N + 1) f (ball 0 ρ))
    (hb : ∀ x ∈ ball (0 : Phys) ρ, ‖iteratedFDeriv ℝ (N + 1) f x‖ ≤ C)
    {x : Phys} (hx : x ∈ ball (0 : Phys) ρ) :
    |f x - taylorPolyAt f N 0 x| ≤ C * ‖x‖ ^ (N + 1) := by
  have h := taylor_remainder_le (f := f) (n := N) (a := 0) (y := x) (C := C)
    (fun t ht => hf.contDiffAt (isOpen_ball.mem_nhds (segment_mem hx ht)))
    (fun t ht => hb _ (segment_mem hx ht))
  rw [zero_add, Real.norm_eq_abs] at h
  exact h

end ThermalCrystals.Ground
