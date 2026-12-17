import ThermalCrystals.Ground.GenericConormalMovedColumn
import ThermalCrystals.Ground.GenericConormalSourceKernels

/-! # Bounds on the actual finite-time coefficients in the moved equation -/

noncomputable section
open MeasureTheory Metric Set
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
local notation "μ" => (volume : Measure Phys)

private theorem scale_change (V : ConormalGenerator) {t : ℝ} (ht : |t| ≤ 1) :
    V.scale t ≤ Real.exp 1 ∧ |V.scale t-1| ≤ |t| *Real.exp 1 ∧ |(V.scale t)^2-1| ≤ |t| *(Real.exp 1*(Real.exp 1+1)) := by
  have bound : V.scale t ≤ Real.exp 1 := by
    cases V with
    | dilation => exact Real.exp_le_exp.mpr (abs_le.mp ht).2
    | rotation _ => exact Real.one_le_exp (by norm_num)
  have first : |V.scale t-1| ≤ |t| *Real.exp 1 := by
    cases V with
    | rotation _ => simp [scale];positivity
    | dilation =>
      have mv := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt) (fun s (h : s∈Icc (-1:ℝ) 1) => by
          simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using Real.exp_le_exp.mpr h.2)
        (show (0:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num) (abs_le.mp ht)
      simpa only [scale,Real.norm_eq_abs,Real.exp_zero,sub_zero,mul_comm |t|] using mv
  refine ⟨bound,first,?_⟩
  rw [show (V.scale t)^2-1=(V.scale t-1)*(V.scale t+1) by ring,abs_mul,abs_of_pos (by linarith [V.scale_pos t] : 0<V.scale t+1)]
  calc _ ≤ (|t| * Real.exp 1)*(Real.exp 1+1) := mul_le_mul first (add_le_add bound (le_refl 1)) (by linarith [V.scale_pos t]) (by positivity)
       _ = |t| * (Real.exp 1*(Real.exp 1+1)) := mul_assoc ..

/-- Uniform fixed-volume first-order perturbation of the *entire* scaled form
and of the physical point-pole strength on a contained Cartesian ball. Only
the original finite-system scalar-pair jets enter. -/
theorem moved_coefficients {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (V : ConormalGenerator) {U : Set Phys} (ho : IsOpen U) (conv : Convex ℝ U) (F : ConormalChartForm Q U)
    (R Z : ℝ) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t : ℝ), |t| ≤ 1 → ∀ x∈U, ‖x‖ ≤ R → V.flow t x∈U →
      |V.scale t*Z-Z| ≤ |t| *D ∧ ‖((((V.scale t)^2 : ℝ) : ℂ) • F.val (V.flow t x))-F.val x‖ ≤ |t| *D := by
  obtain ⟨C,hC,cap⟩ := F.bound 1
  let scaleCap := Real.exp 1
  let D := scaleCap* |Z| + (scaleCap*(scaleCap+1)*C+C*‖V.generatorMap‖*scaleCap*R)
  have lpos : 0 ≤ scaleCap := (Real.exp_pos _).le
  have vb (x : Phys) (hx : x∈U) : ‖F.val x‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro f
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    simpa only [norm_iteratedFDeriv_zero] using cap 0 (by norm_num) x hx f h
  have vcap : 0 ≤ scaleCap*(scaleCap+1)*C+C*‖V.generatorMap‖*scaleCap*R := by positivity
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro t ht x hx xr within
  obtain ⟨_,s₁,s₂⟩ := scale_change V ht
  have form := V.chartForm_flow F.val conv hC (fun y hy f h => ((F.smooth f h).differentiableOn (by simp)).differentiableAt (ho.mem_nhds hy))
    (fun y hy f h => by simpa only [norm_iteratedFDeriv_one] using cap 1 le_rfl y hy f h) x ht hx within
  refine ⟨?_,?_⟩
  · rw [show V.scale t*Z-Z=(V.scale t-1)*Z by ring,abs_mul]
    apply (mul_le_mul_of_nonneg_right s₁ (abs_nonneg Z)).trans
    calc _ = |t| *(scaleCap* |Z|) := by ring
         _  ≤  _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right vcap) (abs_nonneg _)
  · let f := F.val (V.flow t x)
    have alg : ((((V.scale t)^2:ℝ):ℂ) • f)-F.val x=(((V.scale t)^2-1:ℝ):ℂ) • f+(f-F.val x) := by
      ext a b
      simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    rw [show F.val (V.flow t x)=f from rfl,alg]
    apply (norm_add_le ((((V.scale t)^2-1:ℝ):ℂ) • f) (f-F.val x)).trans
    have scaled : ‖((((V.scale t)^2-1:ℝ):ℂ) • f)‖ ≤ |(V.scale t)^2-1| * C := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro a
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro b
      change ‖((((V.scale t)^2-1:ℝ):ℂ) * f a b)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have op := ((f a).le_opNorm b).trans (mul_le_mul_of_nonneg_right ((f.le_opNorm a).trans (mul_le_mul_of_nonneg_right (vb _ within) (norm_nonneg a))) (norm_nonneg b))
      exact (mul_le_mul_of_nonneg_left op (abs_nonneg _)).trans_eq (by ring)
    have left := scaled.trans (mul_le_mul_of_nonneg_right s₂ hC)
    apply (add_le_add left form).trans
    calc _  ≤  |t| *(scaleCap*(scaleCap+1))*C+|t| *(C*‖V.generatorMap‖*scaleCap*R) := by gcongr
         _ = |t| *(scaleCap*(scaleCap+1)*C+C*‖V.generatorMap‖*scaleCap*R) := by ring
         _  ≤  _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ scaleCap* |Z|)) (abs_nonneg _)

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
