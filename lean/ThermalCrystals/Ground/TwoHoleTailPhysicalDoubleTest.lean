import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleDirection
import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate

/-! Pointwise transfer of the second drift source. The test keeps
one mask. Its second mask moves with the two shifts, and only the
endpoint on the wider column is used for domination. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem move_real (t : ℝ) (f u : K) :
    ⟪t • f, u⟫_ℂ = ⟪f, t • u⟫_ℂ := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- a and b include the same angular weight and the two radial
x cutoffs. r and s are the y cutoffs at y and y+h+k respectively. -/
theorem physical_double_mask_bound (T W M : K →L[ℂ] K) (self : T.adjoint = T)
    (factor : ∀ u, M (W u) = T u) (unit : ‖M‖ ≤ 1)
    (a b r s : ℝ) (nest : |a| ≤ b) (hr : |r| ≤ 1) (flat : r ≠ 0 → s = 1)
    (f u : K) :
    ‖⟪a^2 • (r • T (r • T f)), u⟫_ℂ‖ ≤ ‖a • (r • T f)‖ * ‖b • (s • W u)‖ := by
  have eq : ⟪a^2 • (r • T (r • T f)), u⟫_ℂ =
      ⟪a • (r • T f), a • (r • T u)⟫_ℂ := by
    have moveT (x y : K) : ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ := by
      rw [← T.adjoint_inner_left, self]
    rw [sq, ← smul_smul, move_real a, move_real a, move_real r, moveT]
    simp only [T.map_smul_of_tower]
    rw [move_real a, smul_comm r a, smul_comm r a]
  rw [eq]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  by_cases h : r = 0
  · rw [h, zero_smul, smul_zero, norm_zero]
    exact norm_nonneg _
  have hb := (abs_nonneg a).trans nest
  have hc : ‖T u‖ ≤ ‖W u‖ := by
    rw [← factor u]
    exact (M.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) unit)
  simp only [flat h, one_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact mul_le_mul nest ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hc)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hb

private theorem direction_pair_le (v : Phys) (p : Fin 3 → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (d : Fin 3 → ℝ) (hp : ∀ i, ‖p i‖ ≤ B * d i) :
    ‖∑ i, v i • p i‖ ≤ ‖v‖ * B * Real.sqrt (∑ i, (d i)^2) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i|) d
  have size : (∑ i, |v i|^2) = ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [size] at cs
  have bound : (∑ i, |v i| * d i) ≤ ‖v‖ * Real.sqrt (∑ i, (d i)^2) := by
    have h := Real.sqrt_le_sqrt cs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
    exact (le_abs_self _).trans h
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, B * (|v i| * d i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, mul_left_comm B]
      exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm ‖v‖ B, mul_assoc]
      exact mul_le_mul_of_nonneg_left bound hB

/-- No dimension loss. The right side separates precisely the two
densities to which the existing Hardy bounds apply. -/
theorem physical_double_drift_pointwise (T W M : K →L[ℂ] K) (self : T.adjoint = T)
    (factor : ∀ u, M (W u) = T u) (unit : ‖M‖ ≤ 1)
    (a b r s : ℝ) (nest : |a| ≤ b) (hr : |r| ≤ 1) (flat : r ≠ 0 → s = 1)
    (y h k : Phys) (hy : y ≠ 0) (hz : y+h+k ≠ 0)
    (c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    (f : K) (u : Fin 3 → K) :
    let v := (physicalUnit y - physicalUnit (y+h)) - (physicalUnit (y+k) - physicalUnit (y+h+k))
    ‖(c*d) • ∑ i, v i • ⟪a^2 • (r • T (r • T f)), u i⟫_ℂ‖ ≤
      8 * (‖a • (r • T f)‖ / ‖y‖) *
        (Real.sqrt (∑ i, ‖b • (s • W (u i))‖^2) / ‖y+h+k‖) := by
  intro v
  let B := ‖a • (r • T f)‖
  let D := Real.sqrt (∑ i, ‖b • (s • W (u i))‖^2)
  have hb : 0 ≤ B := norm_nonneg _
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have norm := direction_pair_le v (fun i => ⟪a^2 • (r • T (r • T f)), u i⟫_ℂ)
    B hb (fun i => ‖b • (s • W (u i))‖)
    (fun i => physical_double_mask_bound T W M self factor unit a b r s nest hr flat f (u i))
  have scale : |c| * ‖h‖ * (|d| * ‖k‖) ≤ 1 :=
    (mul_le_mul hs ks (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |c| * |d| * (‖v‖ * B * D) :=
      mul_le_mul_of_nonneg_left norm (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ |c| * |d| * (8 * ‖h‖ * ‖k‖ / (‖y‖ * ‖y+h+k‖) * B * D) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (physical_double_direction y h k hy hz) hb) hd)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (|c| * ‖h‖ * (|d| * ‖k‖)) * (8 * (B / ‖y‖) * (D / ‖y+h+k‖)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) scale

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
