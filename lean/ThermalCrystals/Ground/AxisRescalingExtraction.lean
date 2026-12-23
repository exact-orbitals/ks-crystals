module

public import ThermalCrystals.Ground.AxisRescalingWeakLimit
public import ThermalCrystals.Ground.AxisRescalingCompactSubsequence
public import ThermalCrystals.Ground.AxisRescalingMollifier

/-! Compactness of normalized two-pole rescalings on a growing product chart. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem moving_ball_subset_zero {d : ℕ} {R : ℝ} {x : Chart d}
    (hx : x ∈ ball 0 R) : ball x 2 ⊆ ball 0 (R+3) := by
  intro y hy
  rw [mem_ball] at hx hy ⊢
  have ht := dist_triangle y x 0
  linarith

private theorem fixed_average_near {d : ℕ} {r : ℕ → ℝ} {u f : ℕ → Chart d → ℂ}
    (hr : Tendsto r atTop atTop)
    (hcont : ∀ i, ContinuousOn (u i) (ball 0 (r i)))
    (hu : ∀ i, IntegrableOn (u i) (ball 0 (r i)))
    (hf : ∀ i, IntegrableOn (f i) (ball 0 (r i)))
    (hpde : ∀ i, WeakPoissonOn (ball 0 (r i)) (u i) (f i))
    (hsmall : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᵐ z ∂volume.restrict (ball 0 R),
      ‖f i z‖ ≤ ε*(1+poles z))
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ ball 0 R,
      ‖average (ball 0 (r i)) (kernel d) 1 (u i) x-u i x‖ < ε := by
  let K := 4*jetBound (differenceTest d) 0 *
    (chartPoleConstant d*2^(2*d+5)+volumeConstant d*2^(dimension d))
  let δ := ε/(|K|+1)
  have hK : 0 < |K|+1 := by positivity
  have hδ : 0 < δ := div_pos hε hK
  filter_upwards [hr.eventually_ge_atTop (R+3), hsmall (R+3) δ hδ] with i hir hi x hx
  have hb := moving_ball_subset_zero hx
  have hs : ball x 2 ⊆ ball 0 (r i) := hb.trans (ball_subset_ball hir)
  have hxin : x ∈ ball 0 (r i) := hs (mem_ball_self (by norm_num))
  have hloc : ∀ᵐ z ∂volume.restrict (ball x 2), ‖f i z‖ ≤ δ*(1+poles z) :=
    ae_mono (Measure.restrict_mono_set _ hb) hi
  have h : ‖average (ball 0 (r i)) (kernel d) 1 (u i) x-u i x‖ ≤ δ*K := by
    simpa only [K, inv_one, one_pow, mul_one] using (hpde i).rescaled_average_error
      (hu i) (hf i) ((hcont i).continuousAt (isOpen_ball.mem_nhds hxin))
      (t := 1) (by norm_num) hδ.le (by simpa only [mul_one] using hs)
      (by simpa only [mul_one] using hloc)
  exact h.trans_lt (calc
    δ*K ≤ δ* |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hδ.le
    _ < δ*(|K|+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ ε hK.ne')

private theorem fixed_average_lipschitz {d : ℕ} {r M R : ℝ} {u : Chart d → ℂ}
    (hr : R+3 ≤ r) (hu : IntegrableOn u (ball 0 r))
    (hM : ∀ z ∈ ball 0 (R+3), ‖u z‖ ≤ M) :
    ∀ x ∈ ball 0 R, ∀ y ∈ ball 0 R,
      ‖average (ball 0 r) (kernel d) 1 u y-average (ball 0 r) (kernel d) 1 u x‖ ≤
        (jetBound (kernel d) 1*(M * (volume (ball (0 : Chart d) 2)).toReal))*‖y-x‖ := by
  have hs := average_smooth (kernel_smooth d) (kernel_compact d) hu
    (by norm_num : (0:ℝ) ≤ 1)
  intro x hx y hy
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hs.differentiable (by simp) w) ?_ (convex_ball _ _) hx hy
  intro w hw
  have hb := moving_ball_subset_zero hw
  have hbr : ball w 2 ⊆ ball 0 r := hb.trans (ball_subset_ball hr)
  have hj := average_jet_bound (kernel_smooth d) (kernel_compact d) (fun _ => kernel_zero)
    hu (a := 1) (by norm_num) 1 w
  simp only [one_pow, one_mul, inv_one, mul_one, norm_iteratedFDeriv_one] at hj
  rw [Measure.restrict_restrict_of_subset hbr] at hj
  have hI : (∫ z in ball w 2, ‖u z‖) ≤ M * (volume (ball (0 : Chart d) 2)).toReal := by
    have h : (∫ z in ball w 2, ‖u z‖) ≤ ∫ _ in ball w 2, M := by
      apply integral_mono_ae (hu.mono_set hbr).norm
        (integrableOn_const measure_ball_lt_top.ne)
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact hM z (hb hz)
    rw [setIntegral_const, smul_eq_mul, mul_comm _ M] at h
    have hv := (chart_volume w (by norm_num : (0:ℝ)<2)).trans
      (chart_volume (0 : Chart d) (by norm_num : (0:ℝ)<2)).symm
    rw [hv] at h
    exact h
  exact hj.trans (mul_le_mul_of_nonneg_left hI (jetBound_nonneg _ _))

/-- Normalized two-pole solutions with bounded local profiles and vanishing
weighted sources have one subsequence converging on every compact chart
ball, with a harmonic limit in the weak product-chart sense. -/
theorem exists_locallyUniform_zero_source_subsequence {d : ℕ} {r : ℕ → ℝ}
    {u f : ℕ → Chart d → ℂ} (hr : Tendsto r atTop atTop)
    (hcont : ∀ i, ContinuousOn (u i) (ball 0 (r i)))
    (hu : ∀ i, IntegrableOn (u i) (ball 0 (r i)))
    (hf : ∀ i, IntegrableOn (f i) (ball 0 (r i)))
    (hpde : ∀ i, WeakPoissonOn (ball 0 (r i)) (u i) (f i))
    (hpde_local : ∀ R : ℝ, ∀ᶠ i in atTop, WeakPoissonOn (ball 0 R) (u i) (f i))
    (hbounded : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ i in atTop, ∀ z ∈ ball 0 R, ‖u i z‖ ≤ M)
    (hsmall : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᵐ z ∂volume.restrict (ball 0 R),
      ‖f i z‖ ≤ ε*(1+poles z)) :
    ∃ H : C(Chart d, ℂ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun i => u (σ i)) H atTop (closedBall 0 R)) ∧
      ∀ R : ℝ, WeakPoissonOn (ball 0 R) H 0 := by
  let v (i : ℕ) : C(Chart d, ℂ) :=
    ⟨average (ball 0 (r i)) (kernel d) 1 (u i),
      (average_smooth (kernel_smooth d) (kernel_compact d) (hu i) (by norm_num)).continuous⟩
  have hnear (R ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ ball 0 R,
      ‖v i x-u i x‖ < ε := fixed_average_near hr hcont hu hf hpde hsmall R ε hε
  have hvbound (x : Chart d) : ∃ M : ℝ, ∀ᶠ i in atTop, ‖v i x‖ ≤ M := by
    let R := ‖x‖+1
    have hx : x ∈ ball 0 R := mem_ball_zero_iff.mpr (lt_add_one _)
    obtain ⟨M, hM⟩ := hbounded R
    refine ⟨M+1, ?_⟩
    filter_upwards [hM, hnear R 1 zero_lt_one] with i hi hn
    calc
      ‖v i x‖ = ‖(v i x-u i x)+u i x‖ := by rw [sub_add_cancel]
      _ ≤ ‖v i x-u i x‖+‖u i x‖ := norm_add_le _ _
      _ ≤ 1+M := add_le_add (hn x hx).le (hi x hx)
      _ = _ := add_comm _ _
  have hequi (x : Chart d) (ε : ℝ) (hε : 0 < ε) :
      ∃ a > (0:ℝ), ∀ᶠ i in atTop, ∀ y ∈ ball x a, dist (v i x) (v i y) < ε := by
    let R := ‖x‖+2
    obtain ⟨M, hM⟩ := hbounded (R+3)
    let C := jetBound (kernel d) 1*(M*(volume (ball (0 : Chart d) 2)).toReal)
    let a := min 1 (ε/(|C|+1))
    have hC : 0 < |C|+1 := by positivity
    have ha : 0 < a := lt_min zero_lt_one (div_pos hε hC)
    refine ⟨a, ha, ?_⟩
    filter_upwards [hM, hr.eventually_ge_atTop (R+3)] with i hi hir y hy
    have hx : x ∈ ball 0 R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
    have hyx := mem_ball.mp hy
    have ha1 : a ≤ 1 := min_le_left _ _
    have hyn : y ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      have H := dist_triangle y x (0 : Chart d)
      rw [dist_zero_right, dist_zero_right] at H
      dsimp [R]
      linarith
    have hb := fixed_average_lipschitz hir (hu i) hi x hx y hyn
    have hba : ‖y-x‖ < a := by simpa only [dist_eq_norm] using hyx
    have hbd : ‖y-x‖ < ε/(|C|+1) := hba.trans_le (min_le_right _ _)
    rw [dist_comm, dist_eq_norm]
    change ‖average (ball 0 (r i)) (kernel d) 1 (u i) y -
      average (ball 0 (r i)) (kernel d) 1 (u i) x‖ < ε
    exact hb.trans_lt (calc
      C*‖y-x‖ ≤ (|C|+1)*‖y-x‖ :=
        mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
          (norm_nonneg _)
      _ < (|C|+1)*(ε/(|C|+1)) := mul_lt_mul_of_pos_left hbd hC
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hC.ne'])
  obtain ⟨H, σ, hσ, hlim⟩ := axis_averages_compact_subsequence v hvbound hequi
  have hconv (R : ℝ) : TendstoUniformlyOn (fun i => u (σ i)) H atTop (closedBall 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h₁ := hσ.tendsto_atTop.eventually (hnear (R+1) (ε/2) (half_pos hε))
    have h₂ := (Metric.tendstoUniformlyOn_iff.mp (hlim R)) (ε/2) (half_pos hε)
    filter_upwards [h₁, h₂] with i hi hj z hz
    have hz' := closedBall_subset_ball (lt_add_one R) hz
    have hk := hi z hz'
    have hj' := hj z hz
    rw [dist_eq_norm] at hj' ⊢
    have Ht : ‖H z-u (σ i) z‖ ≤ ‖H z-v (σ i) z‖ + ‖v (σ i) z-u (σ i) z‖ := by
      rw [← sub_add_sub_cancel (H z) (v (σ i) z) (u (σ i) z)] at ⊢
      exact norm_add_le _ _
    linarith
  refine ⟨H, σ, hσ, hconv, fun R => ?_⟩
  apply weakPoissonOn_zero_of_uniform_limit (f := fun i => f (σ i))
    (((H.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Chart d) R))).mono_set
      ball_subset_closedBall) (hconv R)
  · have he := hσ.tendsto_atTop.eventually (hpde_local R)
    have hrad := hσ.tendsto_atTop.eventually (hr.eventually_ge_atTop R)
    filter_upwards [he, hrad] with i hi hir
    exact ⟨hi, (hu (σ i)).mono_set (ball_subset_ball hir)⟩
  · intro ε hε
    exact hσ.tendsto_atTop.eventually (hsmall R ε hε)

end ThermalCrystals.Ground.AxisBootstrap
