import ThermalCrystals.Ground.ShortMeasured

/-! Oscillation of a tested angular mode from one column modulus. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- Both tests use the same column difference. Only the scalar coefficient
needs a separate estimate at the reference column. -/
theorem tested_mode_bound {S : Lattice} {n : ℕ} {u x v w : ColumnSpace' S n}
    {a b : ℂ} {B U D K r : ℝ}
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hD : 0 ≤ D) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hu : ‖u‖ ≤ B*U) (hx : ‖x‖ ≤ U) (hw : ‖w‖ ≤ D)
    (hv : ‖v-w‖ ≤ D * r^(1/2 : ℝ)) (ha : ‖a‖ ≤ K) (hab : ‖a-b‖ ≤ K*r) :
    ‖(inner ℂ u v + a * inner ℂ x v) - (inner ℂ u w + b * inner ℂ x w)‖ ≤
      (B + K) * U * D * (r^(1/2 : ℝ) + r) := by
  have first : ‖inner ℂ u (v-w)‖ ≤ B*U * (D * r^(1/2 : ℝ)) :=
    (norm_inner_le_norm (𝕜 := ℂ) u (v-w)).trans
      (mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hB hU))
  have second : ‖a * inner ℂ x (v-w)‖ ≤ K * (U * (D * r^(1/2 : ℝ))) := by
    rw [norm_mul]
    exact mul_le_mul ha ((norm_inner_le_norm (𝕜 := ℂ) x (v-w)).trans
      (mul_le_mul hx hv (norm_nonneg _) hU)) (norm_nonneg _) hK
  have third : ‖(a-b) * inner ℂ x w‖ ≤ K*r * (U * D) := by
    rw [norm_mul]
    exact mul_le_mul hab ((norm_inner_le_norm (𝕜 := ℂ) x w).trans
      (mul_le_mul hx hw (norm_nonneg _) hU)) (norm_nonneg _) (mul_nonneg hK hr)
  rw [show (inner ℂ u v + a * inner ℂ x v) - (inner ℂ u w + b * inner ℂ x w) =
      (inner ℂ u (v-w) + a * inner ℂ x (v-w)) + (a-b) * inner ℂ x w by
    rw [inner_sub_right,inner_sub_right]
    ring]
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add first second)) third)).trans ?_
  refine (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg hB hU) hD) hr)).trans_eq ?_
  ring

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- A test fixed by the physical mask reads the masked column unchanged. -/
theorem inner_mask {s U : ℝ} {j : ℕ} {ξ : T.TestColumn j}
    (fixed : T.axisTest s U j ξ) (v : T.TestColumn j) :
    inner ℂ ξ ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s) v) =
      inner ℂ ξ v := by
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S(j) N(j) (cellPoint S(j) c) (cellPoint S(j) R)
      (2*s/(T.seq.size j : ℝ))) ξ v
  exact sym.symm.trans (congrArg (fun w => inner ℂ w v) fixed.2)

end CFinalGDRetained
end ThermalCrystals.Ground
