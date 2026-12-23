module

public import ThermalCrystals.Ground.AxisBootstrapRescale

/-! # Source terms vanish in the weak equation for each blow-up coefficient -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem poleMass_cancel (d : ℕ) {t : ℝ} (ht : 0<t) :
    t^2*(t^(dimension d))⁻¹*(2*t)^(2*d+5)=2^(2*d+5)*t := by
  rw [show dimension d=(2*d+5)+1 from rfl,pow_succ,mul_pow]
  field_simp [ht.ne']
  rw [pow_succ t (2*d+5),mul_comm]

private theorem volumeMass_cancel (d : ℕ) {t : ℝ} (ht : 0<t) :
    t^2*(t^(dimension d))⁻¹*(2*t)^(dimension d)=2^(dimension d)*t^2 := by
  rw [mul_pow]
  field_simp [ht.ne']

/-- The rescaled and tested Poisson source vanishes at the specified order. -/
theorem VanishingSource.rescaled_source_test {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Chart d → E} {β L : ℝ} (hL : 0<L) (hf : IntegrableOn f (ball 0 L)) (hs : VanishingSource f β)
    (φ : Chart d → ℝ) {C : ℝ} (hC : 0≤C) (hφ : ∀ z, ‖φ z‖≤C) :
    (fun t : ℝ => t^2 • ∫ z in ball 0 2, φ z • f (t•z)) =o[𝓝[>] 0] fun t => t^β := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let δ := ε/(C+1)
  have hδ : 0<δ := div_pos hε (by positivity)
  obtain ⟨q,p,h,a,b,c,R,hq,hp,hh,ha,hb,hc,hR,H,hcost⟩ := hs δ hδ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<L/2 by positivity)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<R/2 by positivity)),hcost] with t ht htL htR hcst
  change 0<t at ht
  change t<L/2 at htL
  change t<R/2 at htR
  have hft := hf.mono_set (ball_subset_ball (by linarith : 2*t≤L))
  have src := ae_mono (Measure.restrict_mono_set _ (ball_subset_ball (x := (0:Chart d)) (by linarith : 2*t≤R))) H
  have mass := (weighted_source_mass (by positivity : 0<2*t) le_rfl (by simpa using (show 0≤2*t by positivity))
    hq hp hh ha hb hc hft.aestronglyMeasurable src).2
  have test := setIntegral_unit_dilate (fun z : Chart d => φ (t⁻¹•z) • f z) ht
  simp only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at test
  have hbnd : ‖∫ z in ball 0 (2*t), φ (t⁻¹•z) • f z‖ ≤ C*∫ z in ball 0 (2*t), ‖f z‖ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hft.norm.const_mul C)
    filter_upwards with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hφ _) (norm_nonneg _)
  rw [test,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg t),Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le β)]
  calc _ ≤ t^2*((t^(dimension d))⁻¹*(C*_)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbnd.trans (mul_le_mul_of_nonneg_left mass hC))
           (by positivity)) (sq_nonneg t)
       _ = C*totalBound d q p h a b c t := by
         unfold totalBound poleEnvelope regularEnvelope
         linear_combination C*((a*(4*(2*t))^q+c*(4*(2*t))^h)*chartPoleConstant d)*poleMass_cancel d ht +
           C*(b*(4*(2*t))^p*volumeConstant d)*volumeMass_cancel d ht
       _ ≤ (C+1)*(δ*t^β) := (mul_le_mul_of_nonneg_left hcst hC).trans
         (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ.le (Real.rpow_nonneg ht.le _)))
       _ = _ := by dsimp only [δ]; field_simp [(show C+1≠0 by positivity)]

end ThermalCrystals.Ground.AxisBootstrap
