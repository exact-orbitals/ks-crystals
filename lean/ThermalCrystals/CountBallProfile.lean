module

public import ThermalCrystals.CountRadialProfile

/-! A smooth function that equals one on a ball and is supported in the ball of twice the radius,
used to count electrons. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Interacting

/-- A smooth function equal to one on the unit ball and supported in the ball of radius two. -/
def ballBump : ContDiffBump (0:Phys) := ⟨1,2,by norm_num,by norm_num⟩
/-- The scaled variable `(x - z) / a`. -/
def ballArg (z : Phys) (a : ℝ) (x : Phys) := a⁻¹ • (x-z)
/-- The square of a smooth bump function about `z` that equals one for `|x - z| ≤ a` and vanishes
for `|x - z| ≥ 2a`. -/
def ballCount (z : Phys) (a : ℝ) (x : Phys) := (ballBump (ballArg z a x))^2

theorem ballCount_smooth (z : Phys) (a : ℝ) : ContDiff ℝ ∞ (ballCount z a) := by
  have arg : ContDiff ℝ ∞ (ballArg z a) := (contDiff_id.sub (contDiff_const (c:=z))).const_smul a⁻¹
  exact (ballBump.contDiff.comp arg).pow 2

theorem ballCount_range (z : Phys) (a : ℝ) (x : Phys) : 0 ≤ ballCount z a x ∧ ballCount z a x ≤ 1 :=
  ⟨sq_nonneg _,(sq_le_one_iff₀ ballBump.nonneg).mpr ballBump.le_one⟩

theorem ballCount_plateau (z : Phys) {a : ℝ} (ha : 0<a) {x : Phys} (hx : x∈closedBall z a) :
    ballCount z a x = 1 := by
  have small : ballArg z a x ∈ closedBall (0:Phys) ballBump.rIn := by
    change dist (a⁻¹ • (x-z)) 0 ≤ 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),←div_eq_inv_mul,div_le_one ha]
    simpa [mem_closedBall,dist_eq_norm] using hx
  simp [ballCount,ballBump.one_of_mem_closedBall small]

theorem ballCount_support (z : Phys) {a : ℝ} (ha : 0<a) : tsupport (ballCount z a) ⊆ closedBall z (2*a) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra big
  have far : 2*a<‖x-z‖ := by simpa [mem_closedBall,dist_eq_norm] using big
  have hz : ballBump (ballArg z a x)=0 := by
    apply ballBump.zero_of_le_dist
    change 2 ≤ dist (a⁻¹ • (x-z)) 0
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),←div_eq_inv_mul]
    exact (le_div_iff₀ ha).mpr far.le
  exact hx (by simp [ballCount,hz])

/-- The square of its gradient is bounded by its value: `ℓ² |∇f|² ≤ C f` for `ℓ ≤ a`, with `C`
independent of the ball. -/
theorem ballCount_gradient_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Phys) {a ℓ : ℝ}, 0<ℓ → ℓ≤a → ∀ x,
    (∑ j : Fin 3, (ℓ*fderiv ℝ (ballCount z a) x (EuclideanSpace.single j 1))^2) ≤ C*ballCount z a x := by
  have hc : Continuous (fderiv ℝ (ballBump : Phys → ℝ)) := (ballBump.contDiff (n:=1)).continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support (ballBump.hasCompactSupport.fderiv ℝ)
  refine ⟨12*B^2,by positivity,?_⟩
  intro z a ℓ hl scale x
  have ha := hl.trans_le scale
  let y := ballArg z a x
  let b : ℝ := ballBump y
  have per j : (ℓ*fderiv ℝ (ballCount z a) x (EuclideanSpace.single j 1))^2 ≤ 4*B^2*b^2 := by
    let v : Phys := EuclideanSpace.single j 1
    let h := fderiv ℝ (ballBump:Phys → ℝ) y v
    have dh : |h| ≤ B := by
      have hv : ‖v‖=1 := by simp [v,PiLp.norm_single]
      simpa [h,←Real.norm_eq_abs,hv] using ((fderiv ℝ (ballBump:Phys → ℝ) y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))
    have arg : HasFDerivAt (ballArg z a) (a⁻¹ • ContinuousLinearMap.id ℝ Phys) x :=
      ((hasFDerivAt_id x).sub_const z).const_smul a⁻¹
    have df := ((ballBump.contDiff (n:=1)).differentiable (by simp) y).hasFDerivAt.comp x arg
    have dg := df.mul df
    have eqn : fderiv ℝ (ballCount z a) x v = 2*b*(a⁻¹*h) := by
      change fderiv ℝ (fun s => (ballBump (ballArg z a s))^2) x v = _
      simp_rw [pow_two]
      change fderiv ℝ (((ballBump : Phys → ℝ) ∘ ballArg z a)*((ballBump : Phys → ℝ) ∘ ballArg z a)) x v = _
      rw [dg.fderiv]
      simp [b,h,y]; ring
    change (ℓ*fderiv ℝ (ballCount z a) x v)^2 ≤ _
    rw [eqn,show (ℓ*(2*b*(a⁻¹*h)))^2=4*b^2*((ℓ/a)^2*h^2) by ring]
    have factor := (sq_le_one_iff₀ (div_nonneg hl.le ha.le)).mpr ((div_le_one ha).mpr scale)
    have hh : h^2 ≤ B^2 := by simpa only [←sq,sq_abs] using mul_self_le_mul_self (abs_nonneg _) dh
    have hprod := mul_le_mul factor hh (sq_nonneg _) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left hprod (show 0≤4*b^2 by positivity)]
  calc
    _ ≤ ∑ _j : Fin 3, 4*B^2*b^2 := Finset.sum_le_sum fun j _ => per j
    _ = _ := by simp [b,y,ballCount]; ring

end ThermalCrystals.Interacting
