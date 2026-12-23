module

public import ThermalCrystals.LowerBoundOfAverages
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Smooth orbitals in small balls

A smooth function supported in the unit ball with `∫ b² = 1` is scaled to radius `r` and moved to
the centre `z`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff Laplacian
namespace ThermalCrystals.Interacting.TaggedHessian

/-- There is a bounded smooth function `b` supported in the unit ball with `∫ b² = 1`. -/
theorem exists_anchor_profile :
    ∃ b : Phys → ℝ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ closedBall 0 1 ∧
      (∫ x,b x^2)=1 ∧ ∃ C≥(0:ℝ), ∀ x,b x^2 ≤ C := by
  let β : ContDiffBump (0:Phys) := ⟨1/2,1,by norm_num,by norm_num⟩
  let m := ∫ x,β x^2
  have hm : 0 < m := (β.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (β.hasCompactSupport.comp_left (g:=fun r : ℝ => r^2) (by norm_num)) (fun _ => sq_nonneg _)
    (x:=0) (by rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]; norm_num)
  let b (x : Phys) := β x / Real.sqrt m
  refine ⟨b,β.contDiff.div_const _,?_,?_,m⁻¹,inv_nonneg.mpr hm.le,?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra high
    have low : β x=0 := β.zero_of_le_dist (not_le.mp high).le
    exact hx (by simp [b,low])
  · simp only [b,div_pow,Real.sq_sqrt hm.le,integral_div]
    exact div_self hm.ne'
  · intro x
    have bd := (sq_le_one_iff₀ (β.nonneg (x:=x))).mpr (β.le_one (x:=x))
    change (β x / Real.sqrt m)^2 ≤ m⁻¹
    rw [div_pow,Real.sq_sqrt hm.le,div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right bd (inv_nonneg.mpr hm.le)

/-- The orbital `r^{-3/2} b((x - z)/r)`. -/
def anchorWave (b : Phys → ℝ) (z : Phys) (r : ℝ) (x : Phys) :=
  (Real.sqrt (r^3))⁻¹ * b (r⁻¹ • (x-z))

theorem anchorWave_square_integral (b : Phys → ℝ) (z : Phys) {r : ℝ} (hr : 0<r) :
    (∫ x,anchorWave b z r x ^2) = ∫ x,b x^2 := by
  let q (x : Phys) := b x^2
  have shift := integral_sub_right_eq_self (μ:=volume) (fun x : Phys => q (r⁻¹ • x)) z
  have scale := Measure.integral_comp_inv_smul_of_nonneg volume q hr.le
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at scale
  simp only [anchorWave,mul_pow,integral_const_mul,inv_pow,Real.sq_sqrt (by positivity : 0≤r^3)]
  change (r^3)⁻¹ * (∫ x, q (r⁻¹ • (x-z))) = _
  rw [shift,scale,←mul_assoc,inv_mul_cancel₀ (by positivity : r^3≠0),one_mul]

theorem anchorWave_support {b : Phys → ℝ} (h : tsupport b ⊆ closedBall 0 1) (z : Phys) {r : ℝ} (hr : 0<r) :
    tsupport (anchorWave b z r) ⊆ closedBall z r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have nonzero : b (r⁻¹ • (x-z)) ≠ 0 := fun e => hx (by simp [anchorWave,e])
  have eq := h (subset_tsupport _ nonzero)
  simpa only [mem_closedBall,dist_zero_right,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
    inv_mul_eq_div,div_le_one hr,dist_eq_norm] using eq

theorem anchorWave_mass {b : Phys → ℝ} (unit : (∫ x,b x^2)=1) (z : Phys) {r : ℝ} (hr : 0<r) :
    (∫ x,anchorWave b z r x ^2)=1 := (anchorWave_square_integral b z hr).trans unit

end ThermalCrystals.Interacting.TaggedHessian
