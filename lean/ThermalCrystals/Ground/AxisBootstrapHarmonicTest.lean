module

public import ThermalCrystals.Ground.AxisBootstrapPolynomialTest
public import ThermalCrystals.Ground.AxialTrace

/-! # Harmonicity of every homogeneous coefficient tested in the joint physical chart -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem coefficients_of_small_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (c : ℕ → E) {β : ℝ} (hm : (m:ℝ)≤β)
    (hs : (fun t : ℝ => ∑ k∈Finset.range (m+1), t^k • c k) =o[𝓝[>] 0] fun t => t^β) :
    ∀ k≤m, c k=0 := by
  have comp : (fun t : ℝ => t^β) =O[𝓝[>] 0] fun t => t^m := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
      with t ht ht1
    change 0<t at ht
    change t<1 at ht1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),one_mul,Real.norm_of_nonneg (pow_nonneg ht.le _),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1.le hm
  have small := hs.trans_isBigO comp
  have highest : (fun t : ℝ => t^m • c m) =O[𝓝[>] 0] fun t => t^m := by
    apply Asymptotics.IsBigO.of_bound ‖c m‖
    exact .of_forall fun _ => by rw [norm_smul,mul_comm]
  have lower := small.isBigO.sub highest
  simp only [Finset.sum_range_succ,add_sub_cancel_right] at lower
  have h0 := axial_coefficients_eq_zero_of_bigO m c lower
  have zeroPoly (t : ℝ) : (∑ k∈Finset.range m, t^k • c k)=0 :=
    Finset.sum_eq_zero fun k hk => by rw [h0 k (Finset.mem_range.mp hk),smul_zero]
  have cm := axial_coefficient_eq_zero_of_littleO m (c m) (small.congr_left (fun t => by rw [Finset.sum_range_succ,zeroPoly,zero_add]))
  intro k hk
  exact (lt_or_eq_of_le hk).elim (h0 k) (fun h => h ▸ cm)

/-- A smooth compact test supported on the joint unit chart annihilates every
homogeneous coefficient of the fixed weak expansion. -/
theorem WeakPoissonOn.harmonic_coefficient_test {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u f : Chart d → E} {L β : ℝ} {m : ℕ} (hL : 0<L) (hmβ : (m:ℝ)≤β)
    (hpde : WeakPoissonOn (ball 0 L) u f) (hf : IntegrableOn f (ball 0 L))
    (hcont : ContinuousOn u (ball 0 L)) (hsource : VanishingSource f β)
    {P : FormalMultilinearSeries ℝ (Chart d) E}
    (expansion : (fun z => u z-polynomial P m z) =o[𝓝 0] fun z => radius z^β)
    {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ⊆closedBall 0 1) :
    ∀ k≤m, (∫ z in ball 0 2, laplacian φ z • homogeneousTerm P k z)=0 := by
  have hC : HasCompactSupport φ := (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) hs
  have hlC : HasCompactSupport (laplacian φ) := hC.of_isClosed_subset (isClosed_tsupport _) (laplacian_tsupport φ)
  have hΔ := (laplacian_smooth hφ).continuous
  obtain ⟨C,hc⟩ := hC.exists_bound_of_continuous hφ.continuous
  obtain ⟨K,hk⟩ := hlC.exists_bound_of_continuous hΔ
  have reg := hsource.rescaled_source_test hL hf φ ((norm_nonneg _).trans (hc 0)) hc
  have err := remainder_test ((Nat.cast_nonneg (α := ℝ) m).trans hmβ) expansion (laplacian φ) ((norm_nonneg _).trans (hk 0)) hk
  let c k := ∫ z in ball 0 2, laplacian φ z • homogeneousTerm P k z
  apply coefficients_of_small_polynomial m c hmβ
  apply ((reg.const_smul_left (-2:ℝ)).sub err).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<L/2 by positivity))]
    with t ht htL
  change 0<t at ht
  change t<L/2 at htL
  have huu : ContinuousOn (fun z : Chart d => u (t•z)) (closedBall 0 2) := by
    apply hcont.comp (continuous_const_smul t).continuousOn
    intro z hz
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.le]
    linarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ht.le]
  have huint := ((hΔ.continuousOn.smul huu).integrableOn_compact (μ := volume) (isCompact_closedBall (0:Chart d) 2)).mono_set ball_subset_closedBall
  have hPint := ((hΔ.smul ((polynomial_continuous P m).comp (continuous_const_smul t))).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0:Chart d) 2)).mono_set ball_subset_closedBall
  have hp := hpde.rescale ht (by linarith) hφ hs
  change (-2:ℝ) • (t^2 • _) - (∫ z in ball 0 2, laplacian φ z • (u (t•z)-polynomial P m (t•z))) =
    ∑ k∈Finset.range (m+1), t^k • c k
  simp only [smul_sub,smul_smul,← hp]
  change IntegrableOn (fun z => laplacian φ z • u (t•z)) (ball 0 2) at huint
  change IntegrableOn (fun z => laplacian φ z • polynomial P m (t•z)) (ball 0 2) at hPint
  rw [integral_sub huint hPint,sub_sub_cancel,polynomial_test P m hΔ]

end ThermalCrystals.Ground.AxisBootstrap
