module

public import ThermalCrystals.CountCollarProfile
public import ThermalCrystals.CountIntegral

/-! The boundary weight: the function `(1 + (t/ℓ)²)^(-3/5)` times a cutoff at distance `2r` from the
boundary. -/

open MeasureTheory Set Metric
open scoped ContDiff
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace ThermalCrystals.Interacting

/-- A smooth function on the line equal to one on `[-1, 1]` and supported in `[-2, 2]`. -/
def lineBump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

/-- The weight of an electron at signed distance `t` from the boundary, for a strip of half-width
`ℓ` and a cutoff at distance `2r`. -/
def collarWeight (r ℓ t : ℝ) : ℝ := (lineBump (t/r))^2 * collarProfile (t/ℓ)

theorem collarWeight_smooth (r ℓ : ℝ) : ContDiff ℝ ∞ (collarWeight r ℓ) :=
  (((lineBump.contDiff).comp (contDiff_id.div_const r)).pow 2).mul
    (collarProfile_smooth.comp (contDiff_id.div_const ℓ))

theorem collarWeight_range (r ℓ t : ℝ) : 0 ≤ collarWeight r ℓ t ∧ collarWeight r ℓ t ≤ collarProfile (t/ℓ) := by
  have hc : lineBump (t/r) ≤ 1 := lineBump.le_one
  have nn : 0 ≤ lineBump (t/r) := lineBump.nonneg
  exact ⟨mul_nonneg (sq_nonneg _) (collarProfile_range _).1.le,
    mul_le_of_le_one_left (collarProfile_range _).1.le (by nlinarith [mul_le_mul_of_nonneg_left hc nn])⟩

theorem collarWeight_plateau {r : ℝ} (hr : 0 < r) (ℓ t : ℝ) (h : |t| ≤ r) :
    collarWeight r ℓ t = collarProfile (t/ℓ) := by
  have distanceBound : |t/r| ≤ 1 := by rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).2 h
  have one := lineBump.one_of_mem_closedBall (x:=t/r) (by change dist (t/r) 0 ≤ 1; simpa only [Real.dist_eq,sub_zero] using distanceBound)
  simp [collarWeight,one]

theorem collarWeight_zero {r : ℝ} (hr : 0 < r) (ℓ t : ℝ) (h : 2*r ≤ |t|) :
    collarWeight r ℓ t = 0 := by
  have distanceBound : 2 ≤ |t/r| := by rw [abs_div,abs_of_pos hr]; exact (le_div_iff₀ hr).2 h
  have zero := lineBump.zero_of_le_dist (x:=t/r) (by change 2 ≤ dist (t/r) 0; simpa only [Real.dist_eq,sub_zero] using distanceBound)
  simp [collarWeight,zero]

private theorem cut_deriv_bound : ∃ B : ℝ, ∀ t, |deriv lineBump t| ≤ B := by
  have hc := lineBump.hasCompactSupport.deriv.isCompact_range ((lineBump.contDiff (n:=1)).continuous_deriv (by simp))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  exact ⟨B,fun t => by simpa [Real.norm_eq_abs] using hB (deriv lineBump t) (mem_range_self t)⟩

/-- The squared derivative is bounded by the weight: `ℓ² w'² ≤ C w` for `ℓ ≤ r`, with `C`
independent of both scales. -/
theorem collarWeight_deriv_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {r ℓ : ℝ}, 0 < ℓ → ℓ ≤ r → ∀ t,
    (ℓ * deriv (collarWeight r ℓ) t)^2 ≤ C * collarWeight r ℓ t := by
  obtain ⟨B,ub⟩ := cut_deriv_bound
  refine ⟨8*B^2+2,by positivity,?_⟩
  intro r ℓ hl le t
  have hr := hl.trans_le le
  let c := lineBump (t/r)
  let v := deriv lineBump (t/r)
  let p := collarProfile (t/ℓ)
  let q := deriv collarProfile (t/ℓ)
  let s := ℓ/r
  have dc : HasDerivAt (fun t => lineBump (t/r)) (v/r) t := by
    convert (((lineBump.contDiff (n:=1)).differentiable (by simp)) (t/r)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const r) using 1 <;> simp [v,Function.comp_def]; ring
  have dp : HasDerivAt (fun t => collarProfile (t/ℓ)) (q/ℓ) t := by
    convert ((collarProfile_smooth.differentiable (by simp)) (t/ℓ)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const ℓ) using 1 <;> simp [q,Function.comp_def]; ring
  have eqn : ℓ * deriv (collarWeight r ℓ) t = c*((2*s*v)*p+c*q) := by
    change ℓ * deriv ((fun x => lineBump (x/r))^2 * (fun x => collarProfile (x/ℓ))) t = _
    rw [((dc.pow 2).mul dp).deriv]
    dsimp [c,s,v,p,q]
    field_simp [hr.ne',hl.ne']
  have sc : 0 ≤ c := lineBump.nonneg
  have sc1 : c ≤ 1 := lineBump.le_one
  have sqc : c^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left sc1 sc]
  have sp := collarProfile_range (t/ℓ)
  have sqp : p^2 ≤ p := by change (collarProfile (t/ℓ))^2 ≤ _; nlinarith [mul_le_mul_of_nonneg_left sp.2 sp.1.le]
  have sv : v^2 ≤ B^2 := by simpa only [← sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) (ub (t/r))
  have sn : 0 ≤ s := div_nonneg hl.le hr.le
  have ss : s ≤ 1 := (div_le_one hr).2 le
  have s2 : s^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left ss sn]
  have est : (s*v)^2 ≤ B^2 := by rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg v) s2).trans sv
  have a : ((s*v)*p)^2 ≤ B^2*p := by rw [mul_pow]; exact mul_le_mul est sqp (sq_nonneg _) (sq_nonneg _)
  have b : (c*q)^2 ≤ p := by rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg q) sqc).trans (collarProfile_deriv_sq _)
  have bound : ((2*s*v)*p+c*q)^2 ≤ (8*B^2+2)*p := by nlinarith [sq_nonneg ((2*s*v)*p-c*q)]
  rw [eqn,mul_pow]
  change c^2*_ ≤ _*(c^2*p)
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg c)).trans_eq (by ring)

end ThermalCrystals.Interacting
