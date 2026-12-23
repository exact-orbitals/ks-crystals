module

public import ThermalCrystals.BilinearInterpolation
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Interpolation for simple functions -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.ForceBalance
local infixr:25 " →ₛ " => SimpleFunc

private def rangeIndex {X : Type*} [MeasurableSpace X] (f : X →ₛ ℂ) : X →ₛ f.range where
  toFun x := ⟨f x, f.mem_range_self x⟩
  measurableSet_fiber' a := by
    convert f.measurableSet_fiber (a:ℂ) using 1
    ext x
    simp [Subtype.ext_iff]
  finite_range' := Set.toFinite _

private def cellIndicator {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    (r : X →ₛ ι) (i : ι) := r.map fun j => if j = i then (1:ℂ) else 0

private theorem partition_expansion {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (r : X →ₛ ι) (v : ι → ℂ) :
    r.map v = ∑ i, v i • cellIndicator r i := by
  ext x
  simp [cellIndicator,smul_eq_mul,Finset.sum_ite_eq]

private theorem partition_moment {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (r : X →ₛ ι) (v : ι → ℂ) (p : ℝ) :
    ∫ x, ‖v (r x)‖^p ∂μ = weightedMoment (fun i => μ.real (r ⁻¹' {i})) p v := by
  classical
  let F (i : ι) := (r ⁻¹' {i}).indicator (fun _ : X => ‖v i‖^p)
  have rep (x) : ‖v (r x)‖^p = ∑ i, F i x := by simp [F,Set.indicator,Finset.sum_ite_eq]
  have hi i : Integrable (F i) μ := (integrable_const _).indicator (r.measurableSet_fiber i)
  simp_rw [rep]
  rw [integral_finsetSum _ fun i _ => hi i]
  unfold weightedMoment
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [F]
  rw [integral_indicator (r.measurableSet_fiber i),setIntegral_const,smul_eq_mul]

private theorem partition_norm {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (r : X →ₛ ι) (v : ι → ℂ) {p : ℝ} (hp : 0 < p) :
    lpNorm (r.map v) (ENNReal.ofReal p) μ =
      (weightedMoment (fun i => μ.real (r ⁻¹' {i})) p v)^p⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    (r.map v).measurable.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  change (∫ x, ‖v (r x)‖^p ∂μ)^p⁻¹ = _
  rw [partition_moment]

/-- A bilinear form on simple functions that is bounded on `L² × L^{6/5}` and on `L^{6/5} × L²` is
bounded on `L^{3/2} × L^{3/2}`, for functions of norm at most one. -/
theorem simple_pair_three_halves_unit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : (X →ₛ ℂ) →ₗ[ℂ] (Y →ₛ ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (left : ∀ u v, ‖B u v‖ ≤ C * lpNorm u 2 μ * lpNorm v (ENNReal.ofReal (6/5)) ν)
    (right : ∀ u v, ‖B u v‖ ≤ C * lpNorm u (ENNReal.ofReal (6/5)) μ * lpNorm v 2 ν)
    (f : X →ₛ ℂ) (g : Y →ₛ ℂ)
    (hf : (∫ x, ‖f x‖^(3/2:ℝ) ∂μ) ≤ 1)
    (hg : (∫ y, ‖g y‖^(3/2:ℝ) ∂ν) ≤ 1) : ‖B f g‖ ≤ C := by
  classical
  let r := rangeIndex f
  let s := rangeIndex g
  let m (i : f.range) := μ.real (r ⁻¹' {i})
  let n (j : g.range) := ν.real (s ⁻¹' {j})
  let K (i : f.range) (j : g.range) := B (cellIndicator r i) (cellIndicator s j)
  have pair (u : f.range → ℂ) (v : g.range → ℂ) :
      B (r.map u) (s.map v) = matrixPair K u v := by
    rw [partition_expansion r,partition_expansion s]
    simp [matrixPair,K,map_sum,LinearMap.sum_apply,map_smul,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let x : f.range → ℂ := Subtype.val
  let y : g.range → ℂ := Subtype.val
  have xs : r.map x = f := by ext; rfl
  have ys : s.map y = g := by ext; rfl
  rw [← xs,← ys,pair]
  apply matrixPair_three_halves_unit K m n hC
  · intro u v
    rw [← pair]
    have h := left (r.map u) (s.map v)
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, partition_norm μ r u (by norm_num),
      partition_norm ν s v (by norm_num)] at h
    convert h using 1; norm_num [m,n]
  · intro u v
    rw [← pair]
    have h := right (r.map u) (s.map v)
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,partition_norm μ r u (by norm_num),
      partition_norm ν s v (by norm_num)] at h
    convert h using 1; norm_num [m,n]
  · rw [show weightedMoment m (3/2) x = ∫ z, ‖f z‖^(3/2:ℝ) ∂μ from (partition_moment μ r x _).symm]
    exact ⟨integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _, hf⟩
  · rw [show weightedMoment n (3/2) y = ∫ z, ‖g z‖^(3/2:ℝ) ∂ν from (partition_moment ν s y _).symm]
    exact ⟨integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _, hg⟩

private theorem normalized_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X →ₛ ℂ) (hf : lpNorm f (ENNReal.ofReal (3/2)) μ ≤ 1) :
    (∫ x, ‖f x‖^(3/2:ℝ) ∂μ) ≤ 1 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) ENNReal.ofReal_ne_top f.measurable.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/2)] at hf
  apply (Real.rpow_le_rpow_iff (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
    (by norm_num : (0:ℝ)<(3/2:ℝ)⁻¹)).mp
  simpa only [Real.one_rpow] using hf

private theorem simple_scaled_norm {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z)
    (u : Z →ₛ ℂ) {r : ℝ} {p : ℝ≥0∞} (nn : 0 ≤ r) (hr : lpNorm u p ρ = r) (nz : r ≠ 0) :
    lpNorm (((r⁻¹:ℝ):ℂ) • u : Z →ₛ ℂ) p ρ ≤ 1 := by
  change lpNorm (((r⁻¹:ℝ):ℂ) • (u : Z → ℂ)) p ρ ≤ 1
  rw [lpNorm_const_smul, hr]
  simp [abs_of_nonneg nn,nz]

/-- The same bound for all simple functions. -/
theorem simple_pair_three_halves {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : (X →ₛ ℂ) →ₗ[ℂ] (Y →ₛ ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (left : ∀ u v, ‖B u v‖ ≤ C * lpNorm u 2 μ * lpNorm v (ENNReal.ofReal (6/5)) ν)
    (right : ∀ u v, ‖B u v‖ ≤ C * lpNorm u (ENNReal.ofReal (6/5)) μ * lpNorm v 2 ν)
    (f : X →ₛ ℂ) (g : Y →ₛ ℂ) :
    ‖B f g‖ ≤ C * lpNorm f (ENNReal.ofReal (3/2)) μ * lpNorm g (ENNReal.ofReal (3/2)) ν := by
  let p := ENNReal.ofReal (3/2)
  let a := lpNorm f p μ
  let b := lpNorm g p ν
  have hp : p ≠ 0 := by dsimp only [p]; norm_num
  have ha : 0 ≤ a := lpNorm_nonneg
  have hb : 0 ≤ b := lpNorm_nonneg
  by_cases az : a = 0
  · have h := left f g
    have nf := (lpNorm_eq_zero (f.memLp_of_isFiniteMeasure p μ) hp).mp az
    have zero2 := (lpNorm_eq_zero (f.memLp_of_isFiniteMeasure 2 μ) (by norm_num)).mpr nf
    change _ ≤ C*a*b
    simpa only [az,zero2,mul_zero,zero_mul] using h
  by_cases bz : b = 0
  · have h := right f g
    have nf := (lpNorm_eq_zero (g.memLp_of_isFiniteMeasure p ν) hp).mp bz
    have zero2 := (lpNorm_eq_zero (g.memLp_of_isFiniteMeasure 2 ν) (by norm_num)).mpr nf
    change _ ≤ C*a*b
    simpa only [bz,zero2,mul_zero] using h
  let F := ((a⁻¹:ℝ):ℂ) • f
  let G := ((b⁻¹:ℝ):ℂ) • g
  have H := simple_pair_three_halves_unit μ ν B hC left right F G
    (normalized_moment μ F (simple_scaled_norm μ f ha rfl az)) (normalized_moment ν G (simple_scaled_norm ν g hb rfl bz))
  change _ ≤ C*a*b
  have eq : a*b*‖B F G‖ = ‖B f g‖ := by
    simp [F,G,LinearMap.smul_apply,abs_of_nonneg ha,abs_of_nonneg hb]
    field_simp
  rw [← eq]
  exact (mul_le_mul_of_nonneg_left H (mul_nonneg ha hb)).trans_eq (by ring)

end ThermalCrystals.ForceBalance
