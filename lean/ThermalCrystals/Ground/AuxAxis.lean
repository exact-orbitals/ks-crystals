import ThermalCrystals.Ground.ShortFormJet
import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-! Smooth receiver probes determine the scalar trace of a bounded mixed jet. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology ContDiff ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained

/-- Keep the gauge in the averaging weight. Its integral against any bump
centred at the given interior point is strictly positive. -/
private theorem axis_point_of_probe {L ζ : ℝ} {f : ℕ → Phys → ℂ}
    (ct : ∀ n, Continuous (f n))
    (probe : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 L →
      Tendsto (fun n => ∫ x : Phys, ψ x • ((Real.exp (-ζ * ‖x‖) : ℂ) * f n x)) atTop (𝓝 0))
    {y : Phys} (hy : y ∈ ball 0 L)
    (osc : ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 y, ∀ n, ‖f n y - f n x‖ ≤ ε) :
    Tendsto (fun n => f n y) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have near : ∀ᶠ x in 𝓝 y, x ∈ ball 0 L ∧ ∀ n, ‖f n y - f n x‖ ≤ ε/2 :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds hy)).and (osc _ (half_pos hε))
  obtain ⟨r,hr,localBound⟩ := nhds_basis_closedBall.eventually_iff.mp near
  let ψ : ContDiffBump y := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have supp : tsupport ψ ⊆ ball 0 L := by
    rw [ψ.tsupport_eq]
    exact fun x hx => (localBound hx).1
  let w := fun x : Phys => ψ x * Real.exp (-ζ * ‖x‖)
  have cw : Continuous w := ψ.continuous.mul (continuous_const.mul continuous_id.norm).rexp
  have sw : HasCompactSupport w :=
    ψ.hasCompactSupport.mul_right (f' := fun x : Phys => Real.exp (-ζ * ‖x‖))
  have iw : Integrable w := cw.integrable_of_hasCompactSupport sw
  have pos (x : Phys) : 0 ≤ w x := mul_nonneg ψ.nonneg (Real.exp_pos _).le
  let m := ∫ x, w x
  have hm : 0 < m := by
    apply integral_pos_of_integrable_nonneg_ne_zero cw iw pos (x := y)
    unfold w
    rw [ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le),one_mul]
    exact (Real.exp_pos _).ne'
  have lim : Tendsto (fun n => ∫ x, w x • f n x) atTop (𝓝 0) := by
    simpa only [w,mul_smul,← Complex.real_smul] using probe ψ ψ.contDiff ψ.hasCompactSupport supp
  filter_upwards [Metric.tendsto_nhds.mp lim (m*(ε/2)) (mul_pos hm (half_pos hε))] with n hn
  rw [dist_zero_right] at hn ⊢
  have it : Integrable (fun x => w x • f n x) :=
    (cw.smul (ct n)).integrable_of_hasCompactSupport (sw.smul_right (f' := f n))
  have diff : ‖m • f n y - ∫ x, w x • f n x‖ ≤ m*(ε/2) := by
    unfold m
    rw [← integral_smul_const,← integral_sub (iw.smul_const _) it,← integral_mul_const]
    refine norm_integral_le_of_norm_le (iw.mul_const _) (ae_of_all _ fun x => ?_)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (pos x)]
    by_cases hx : ψ x = 0
    · simp [w,hx]
    · have mem : x ∈ Function.support ψ := hx
      rw [ψ.support_eq] at mem
      exact mul_le_mul_of_nonneg_left ((localBound (ball_subset_closedBall mem)).2 n) (pos x)
  have tri := norm_le_norm_sub_add (m • f n y) (∫ x, w x • f n x)
  rw [norm_smul,Real.norm_of_nonneg hm.le] at tri
  exact (mul_lt_mul_iff_right₀ hm).mp (by linarith only [tri,diff,hn])

set_option maxHeartbeats 600000 in
/-- The smooth receiver estimates on the ungauged trace give precisely the
axis mass required by the scalar mixed energy, on the same sequence. -/
theorem aux_axis_mass {d : ℕ} {L B : ℝ} (ζ : ℝ)
    (J : ℕ → List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → ℂ)
    (reg : ∀ n, IsMixedSobolevJet (d+3) 2 (J n))
    (energy : ∀ n, mixedJetNormSq (J n) (d+3) 2 ≤ B)
    (probe : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 L →
      Tendsto (fun n => ∫ y : Phys, ψ y • ((Real.exp (-ζ * ‖y‖) : ℂ) *
        mixedPointValue (J n) 0 y)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L,
      ‖mixedPointValue (J n) 0 y‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨A,hA,point⟩ := mixed_pointValue.{0} (2*d+3) 3 (d+3) 2 (by omega) (by norm_num)
  obtain ⟨T,hT,trace⟩ := mixed_trace.{0} (2*d+3) 3 (d+3) 2 (by omega)
  obtain ⟨H,hH,holder⟩ := jet_holder.{0} 3 2 (by norm_num)
  let f := fun n => mixedPointValue (J n) 0
  have ct (n : ℕ) : Continuous (f n) := by
    have c : Continuous (fun y : Phys => ((0 : PartialWaveSpace d),y)) :=
      continuous_const.prodMk continuous_id
    have hc := (point ℂ (J n) (reg n)).1.comp c
    simpa only [Function.comp_def] using hc
  have lim (y : Phys) (hy : y ∈ ball 0 L) : Tendsto (fun n => f n y) atTop (𝓝 0) := by
    refine axis_point_of_probe ct probe hy fun ε hε => ?_
    have c : Continuous (fun x : Phys => H * ‖y-x‖ * (T*B)) := by fun_prop
    have lt : H * ‖y-y‖ * (T*B) < ε^2 := by simpa using pow_pos hε 2
    filter_upwards [(c.tendsto y).eventually (gt_mem_nhds lt)] with x hx n
    obtain ⟨jet,cap⟩ := (trace ℂ (J n) (reg n)).2 0
    have top := hardyJetIntegral_le_hilbertJetNormSq (fun v => ⇑(mixedTrace (J n) v 0)) (le_refl 2)
    have bd := top.trans (cap.trans (mul_le_mul_of_nonneg_left (energy n) hT))
    have sq : ‖f n y - f n x‖ ^ 2 < ε^2 :=
      ((holder ℂ _ jet y x).trans (mul_le_mul_of_nonneg_left bd
        (mul_nonneg hH (norm_nonneg _)))).trans_lt hx
    exact le_of_sq_le_sq sq.le hε.le
  let μ := (volume : Measure Phys).restrict (ball 0 L)
  let D := ENNReal.ofReal (Real.sqrt (A*B)) ^ 2
  have fin : (∫⁻ _ : Phys, D ∂μ) ≠ ⊤ := by
    unfold μ
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact (ENNReal.mul_lt_top (by unfold D; finiteness) measure_ball_lt_top).ne
  have bound (n : ℕ) : (fun y => ‖f n y‖ₑ ^ 2) ≤ᵐ[μ] fun _ => D := by
    refine ae_of_all _ fun y => ?_
    change ‖f n y‖ₑ ^ 2 ≤ D
    rw [← ofReal_norm]
    exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal
      (Real.le_sqrt_of_sq_le (((point ℂ (J n) (reg n)).2.2 0 y).trans
        (mul_le_mul_of_nonneg_left (energy n) hA)))) 2
  have pt : ∀ᵐ y ∂μ, Tendsto (fun n => ‖f n y‖ₑ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simpa [ENNReal.ofReal_pow, ofReal_norm] using (ENNReal.tendsto_ofReal ((lim y hy).norm.pow 2))
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n y => ‖f n y‖ₑ ^ 2) (f := fun _ => 0) (fun _ => D)
    (fun n => (ct n).measurable.eNorm.pow_const _) bound fin pt
  simpa only [lintegral_zero] using h

end ThermalCrystals.Ground.CFinalGDRetained
