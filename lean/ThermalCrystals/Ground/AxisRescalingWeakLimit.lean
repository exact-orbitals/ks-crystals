module

public import ThermalCrystals.Ground.AxisBootstrapWeakPoisson

/-! Passing the normalized two-pole equation to a locally uniform limit. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem continuous_test_laplacian {d : ℕ} {φ : Chart d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (laplacian φ) := by
  have D {f : Chart d → ℝ} (hf : ContDiff ℝ ∞ f) (v : Chart d) :
      ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (ContDiff.sum (fun i _ => D (D hφ (axis i)) (axis i))).continuous

/-- The weak two-pole equation passes to zero source on every fixed
chart ball. The source may retain one inverse power of distance to either
axis; integrable pole mass, not a uniform bound on the source, is used. -/
theorem weakPoissonOn_zero_of_uniform_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u f : ι → Chart d → E} {H : Chart d → E} {R : ℝ}
    (hH : IntegrableOn H (ball 0 R))
    (hunif : TendstoUniformlyOn u H l (closedBall 0 R))
    (heqn : ∀ᶠ i in l, WeakPoissonOn (ball 0 R) (u i) (f i) ∧ IntegrableOn (u i) (ball 0 R))
    (hsource : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ᵐ z ∂volume.restrict (ball 0 R),
      ‖f i z‖ ≤ ε*(1+poles z)) :
    WeakPoissonOn (ball 0 R) H 0 := by
  intro φ hφ hφc hs
  let μ := volume.restrict (ball (0 : Chart d) R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let I (v : Chart d → E) := ∫ z, laplacian φ z • v z ∂μ
  let J (v : Chart d → E) := ∫ z, φ z • v z ∂μ
  have hΔ := continuous_test_laplacian hφ
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Chart d) R).exists_bound_of_continuousOn hΔ.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Chart d) R).exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hAe : ∀ᵐ z ∂μ, ‖laplacian φ z‖ ≤ |A| := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (hA z (ball_subset_closedBall hz)).trans (le_abs_self A)
  have hBe : ∀ᵐ z ∂μ, ‖φ z‖ ≤ |B| := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (hB z (ball_subset_closedBall hz)).trans (le_abs_self B)
  have hI (v : Chart d → E) (hv : Integrable v μ) :
      Integrable (fun z => laplacian φ z • v z) μ :=
    hv.bdd_smul |A| hΔ.aestronglyMeasurable hAe
  have hmass : Integrable (fun z => 1+poles z) μ :=
    (integrableOn_const measure_ball_lt_top.ne).add (poles_integrableOn 0 R)
  let P := ∫ z, (1+poles z) ∂μ
  have hP : 0 ≤ P := integral_nonneg (fun z => add_nonneg zero_le_one (poles_nonneg z))
  let K := |A| * μ.real univ + 2 * |B| * P + 1
  have hK : 0 < K := by dsimp [K]; positivity
  change I H = (-2:ℝ) • ∫ z, φ z • (0 : Chart d → E) z ∂μ
  simp only [Pi.zero_apply, smul_zero, integral_zero]
  have bound (δ : ℝ) (hδ : 0 < δ) : ‖I H‖ ≤ δ := by
    let η := δ / K
    have hη : 0 < η := div_pos hδ hK
    have hηK : η*K = δ := div_mul_cancel₀ δ hK.ne'
    have close := (Metric.tendstoUniformlyOn_iff.mp hunif) η hη
    have witness := heqn.and ((hsource η hη).and close)
    obtain ⟨i, ⟨hi, hui⟩, hfi, hclose⟩ := witness.exists
    have hq : I (u i) = (-2:ℝ) • J (f i) := hi φ hφ hφc hs
    have hd : ‖I H - I (u i)‖ ≤ (|A| * η)*μ.real univ := by
      rw [show I H - I (u i) = ∫ z, laplacian φ z • (H z-u i z) ∂μ by
        simp only [I, smul_sub, integral_sub (hI H hH) (hI (u i) hui)]]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [ae_restrict_mem measurableSet_ball, hAe] with z hz htest
      have hzclose := hclose z (ball_subset_closedBall hz)
      rw [dist_eq_norm] at hzclose
      rw [norm_smul]
      exact mul_le_mul htest hzclose.le (norm_nonneg _) (abs_nonneg A)
    have hj : ‖J (f i)‖ ≤ (|B| * η)*P := by
      rw [show (|B| * η)*P = ∫ z, (|B| * η)*(1+poles z) ∂μ by
        simp only [P, integral_const_mul]]
      apply norm_integral_le_of_norm_le (hmass.const_mul (|B| * η))
      filter_upwards [hfi, hBe] with z hz htest
      rw [norm_smul, mul_assoc]
      exact mul_le_mul htest hz (norm_nonneg _) (abs_nonneg B)
    have hIi : ‖I (u i)‖ ≤ (2* |B| * η)*P := by
      rw [hq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
    calc
      ‖I H‖ = ‖(I H-I (u i))+I (u i)‖ := by rw [sub_add_cancel]
      _ ≤ ‖I H-I (u i)‖+‖I (u i)‖ := norm_add_le _ _
      _ ≤ (|A| * η)*μ.real univ + (2* |B| * η)*P := add_le_add hd hIi
      _ = η*K - η := by dsimp only [K]; ring
      _ ≤ δ := by rw [hηK]; exact sub_le_self _ hη.le
  have hzero : ‖I H‖ ≤ 0 := by
    by_contra! h
    have := bound (‖I H‖/2) (half_pos h)
    linarith
  exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))

end ThermalCrystals.Ground.AxisBootstrap
