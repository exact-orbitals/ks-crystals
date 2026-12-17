import ThermalCrystals.Ground.ShortWeak

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- The finite equations determine every smooth test of the forcing.
Consequently any strong limit of tail convex averages gives the same
weak equation for the limiting row. -/
theorem defect_weak {d : ℕ} {Z ζ L : ℝ} {r : Row d L} {θ : ℕ → ℕ}
    {a : Chart d → ℂ} {f : ℕ → Chart d → ℂ}
    (ha : r.Limit θ a)
    (eq : ∀ n, WeakPoissonOn (ball 0 L) (r.u (θ n)) (physicalSource Z ζ (r.u (θ n)) (f n) 0))
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)))
    {y : ℕ → Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    {v : Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    (tail : ∀ n, y n ∈ convexHull ℝ ((fun j => (hf j).toLp (f j)) '' Set.Ici n))
    (lim : Tendsto y atTop (𝓝 v)) :
    WeakPoissonOn (ball 0 L) a (physicalSource Z ζ a v 0) := by
  let Ω := ball (0 : Chart d) L
  let u := fun n => r.u (θ n)
  let : IsFiniteMeasure (volume.restrict (ball (0 : Chart d) L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have ct (n : ℕ) : ContinuousOn (u n) Ω :=
    (r.equi.continuousOn (θ n)).mono ball_subset_closedBall
  have meas (n : ℕ) : AEStronglyMeasurable (u n) (volume.restrict Ω) :=
    (ct n).aestronglyMeasurable measurableSet_ball
  have bd (n : ℕ) : ∀ᵐ z ∂volume.restrict Ω, ‖u n z‖ ≤ r.B :=
    (ae_restrict_mem measurableSet_ball).mono fun z hz => r.bound _ z (ball_subset_closedBall hz)
  have point : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun n => u n z) atTop (𝓝 (a z)) :=
    (ae_restrict_mem measurableSet_ball).mono fun z hz => ha.point z (ball_subset_closedBall hz)
  let p := fun z : Chart d => Z * pole (2*d+1) z.1 + ζ * pole 1 z.2
  have pm : Measurable p :=
    ((measurable_pole' _).comp measurable_fst).const_mul _ |>.add
      (((measurable_pole' _).comp measurable_snd).const_mul _)
  have ip : IntegrableOn p Ω := by
    refine ((poles_integrableOn (0 : Chart d) L).const_mul (|Z|+|ζ|)).mono'
      pm.aestronglyMeasurable ?_
    filter_upwards with z
    have hx := pole_nonneg (2*d+1) z.1
    have hy := pole_nonneg 1 z.2
    dsimp only [p]
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    unfold poles
    nlinarith only [mul_nonneg (abs_nonneg Z) hy, mul_nonneg (abs_nonneg ζ) hx]
  intro φ hφ hc hs
  have split (w q : Chart d → ℂ) (hw : ContinuousOn w Ω) (hq : IntegrableOn q Ω) :
      (∫ z in Ω, φ z • physicalSource Z ζ w q 0 z) =
        (∫ z in Ω, φ z • p z • w z) + (∫ z in Ω, φ z • q z) := by
    have test {g : Chart d → ℂ} (hg : IntegrableOn g (tsupport φ)) :
        IntegrableOn (fun z => φ z • g z) Ω := by
      refine (hg.continuousOn_smul hφ.continuous.continuousOn hc).of_forall_sdiff_eq_zero
        measurableSet_ball fun z hz => ?_
      rw [image_eq_zero_of_notMem_tsupport hz.2, zero_smul]
    have pp := test ((ip.mono_set hs).smul_continuousOn (hw.mono hs) hc)
    have qq := test (hq.mono_set hs)
    simp only [physicalSource, Pi.zero_apply, add_zero, smul_add, p]
    exact integral_add pp qq
  have lhs := theoremJ_tendsto_setIntegral_smul measurableSet_ball (laplacian_smooth hφ).continuous
    (hc.mono' (fun _ hz => laplacian_tsupport φ (subset_tsupport _ hz)))
    ((laplacian_tsupport φ).trans hs) meas
    (TheoremJSourceConvergent.integrableOn_const_ball r.B).locallyIntegrableOn bd point
  have rhs := theoremJ_tendsto_setIntegral_smul measurableSet_ball hφ.continuous hc hs
    (vn := fun n z => p z • u n z) (v := fun z => p z • a z)
    (G := fun z => ‖p z‖ * r.B)
    (fun n => pm.aestronglyMeasurable.smul (meas n))
    (IntegrableOn.locallyIntegrableOn (ip.norm.mul_const r.B))
    (fun n => (bd n).mono fun z hz => (norm_smul _ _).le.trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
    (point.mono fun z hz => hz.const_smul _)
  have identity (n : ℕ) :
      (∫ z in Ω, φ z • f n z) =
        (-1/2:ℝ) • (∫ z in Ω, laplacian φ z • u n z) - (∫ z in Ω, φ z • p z • u n z) := by
    have e := eq n φ hφ hc hs
    rw [split _ _ (ct n) ((hf n).integrable (by norm_num))] at e
    dsimp only [u, Ω] at e ⊢
    rw [e, smul_smul, show (-1/2:ℝ) * (-2) = 1 by norm_num, one_smul, add_sub_cancel_left]
  have tv := ((lhs.const_smul (-1/2:ℝ)).sub rhs).congr'
    (Eventually.of_forall fun n => (identity n).symm)
  have value := test_limit f hf tail lim φ hφ.continuous hc tv
  rw [split a v (ha.cont.mono ball_subset_closedBall) ((Lp.memLp v).integrable (by norm_num)),
    ← value, add_comm (∫ z in Ω, φ z • p z • a z), sub_add_cancel, smul_smul,
    show (-2:ℝ) * (-1/2) = 1 by norm_num, one_smul]

end ThermalCrystals.Ground.JOrigin
