module

public import ThermalCrystals.Ground.AxisBootstrapWeakPoisson
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The normalized test recovers the continuous representative in the chart interior -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The dilated kernel has unit integral. -/
theorem scaledTest_integral {d : ℕ} {a : ℝ} (ha : 0<a) (w : Chart d) :
    (∫ z, scaledTest (kernel d) a w z) = 1 := by
  let : (volume : Measure (Chart d)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let : (volume : Measure (Chart d)).IsNegInvariant :=
    ⟨((Measure.measurePreserving_neg (volume : Measure (Dim (2*d+1)))).prod
      (Measure.measurePreserving_neg (volume : Measure (Dim 1)))).map_eq⟩
  have h := integral_sub_left_eq_self (fun x : Chart d => kernel d (a•x)) volume w
  have hs := Measure.integral_comp_smul_of_nonneg volume (kernel d) a (hR := ha.le)
  have hd : Module.finrank ℝ (Chart d) = dimension d := by simp [Chart,Dim,dimension]
  simp only [scaledTest,integral_const_mul,h,hs,hd,smul_eq_mul,kernel_integral,mul_one,
    mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]

theorem scaledTest_integral_on {d : ℕ} {Ω : Set (Chart d)} {a : ℝ} (ha : 0<a)
    {w : Chart d} (hball : closedBall w a⁻¹⊆Ω) : (∫ z in Ω, scaledTest (kernel d) a w z)=1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,scaledTest_integral ha]
  intro z hz
  apply image_eq_zero_of_notMem_tsupport
  exact fun H => hz <| hball (scaledTest_tsupport (fun _ => kernel_zero) ha w H)

theorem average_error_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set (Chart d)} {u : Chart d → E} (hu : IntegrableOn u Ω)
    {a ε : ℝ} (ha : 0<a) {w : Chart d} (hball : closedBall w a⁻¹ ⊆ Ω)
    (herr : ∀ z∈closedBall w a⁻¹, ‖u z-u w‖≤ε) :
    ‖average Ω (kernel d) a u w - u w‖≤ε := by
  let K := scaledTest (kernel d) a w
  have hK : Integrable K := (scaledTest_smooth (kernel_smooth d) a w).continuous.integrable_of_hasCompactSupport
    (scaledTest_compact (fun _ => kernel_zero) ha w)
  have hKpos (z : Chart d) : 0≤K z := mul_nonneg (pow_nonneg ha.le _) (kernel_nonneg _)
  have hunit : (∫ z in Ω, K z)=1 := scaledTest_integral_on ha hball
  have hw : u w = ∫ z in Ω, K z • u w := by rw [integral_smul_const,hunit,one_smul]
  have h1 := hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (scaledTest_smooth (kernel_smooth d) a w).continuous (scaledTest_compact (fun _ => kernel_zero) ha w)
  change ‖(∫ z in Ω, K z • u z)-u w‖≤ε
  nth_rw 1 [hw]
  rw [← integral_sub h1 (hK.integrableOn.smul_const _)]
  calc _ ≤ ∫ z in Ω, K z*ε := by
         apply norm_integral_le_of_norm_le (hK.integrableOn.mul_const ε)
         filter_upwards with z
         rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hKpos z)]
         by_cases hz : z∈closedBall w a⁻¹
         · exact mul_le_mul_of_nonneg_left (herr z hz) (hKpos z)
         · have hn : K z=0 := image_eq_zero_of_notMem_tsupport (fun H => hz (scaledTest_tsupport (fun _ => kernel_zero) ha w H))
           simp [hn]
       _ = ε := by rw [integral_mul_const,hunit,one_mul]

/-- The normalized averages converge to the value at each interior point of continuity. -/
theorem average_tendsto {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set (Chart d)} {u : Chart d → E} (hu : IntegrableOn u Ω)
    {w : Chart d} (hΩ : Ω ∈ 𝓝 w) (hcont : ContinuousAt u w) :
    Tendsto (fun t : ℝ => average Ω (kernel d) t⁻¹ u w) (𝓝[>] 0) (𝓝 (u w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hrΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  obtain ⟨s,hs,hsu⟩ := Metric.continuousAt_iff.mp hcont (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)]
    with t ht htr hts
  have hi : 0<t⁻¹ := inv_pos.mpr ht
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (average_error_bound hu hi (ε := ε/2) ?_ ?_) (by linarith)
  · simpa only [inv_inv] using (closedBall_subset_ball htr).trans hrΩ
  · intro z hz
    rw [inv_inv] at hz
    exact le_of_lt <| by simpa only [← dist_eq_norm] using hsu ((mem_closedBall.mp hz).trans_lt hts)

end ThermalCrystals.Ground.AxisBootstrap
