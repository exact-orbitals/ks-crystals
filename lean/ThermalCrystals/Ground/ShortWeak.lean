import ThermalCrystals.Ground.ShortTransfer
import ThermalCrystals.Ground.ShortConvex
import ThermalCrystals.Ground.ShortCap
import ThermalCrystals.Ground.ShortTest
import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.TheoremJLimit

/-! Pass the projected equation to the limit against compact tests.
Finite equations fix the limit against each smooth test. Convex averages
select a single L² representative retaining the two-scale radial estimate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- The radius is chosen before the tolerance for the finite-volume error.
In particular the little-o conclusion is only needed after taking a limit. -/
def DipoleBounds {d : ℕ} (L : ℝ) (F : ℕ → Chart d → ℂ) : Prop :=
  (∃ hf : ∀ n, MemLp (F n) 2 (volume.restrict (ball 0 L)),
    ∃ B : ℝ, ∀ n, ‖(hf n).toLp (F n)‖ ≤ B) ∧
  ∃ ok : Chart d → Prop, (∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z) ∧
  ∀ ε > (0:ℝ), ∀ᶠ z : Chart d in 𝓝 0, ok z → ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
    ‖F n z‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ + δ

theorem projected_weak {d : ℕ} {Z ζ L : ℝ} {r : Row d L} {θ : ℕ → ℕ}
    {a : Chart d → ℂ} {f : ℕ → Chart d → ℂ}
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    (hL : 0 < L) (ha : r.Limit θ a)
    (eq : ∀ n, WeakPoissonOn (ball 0 L) (r.u (θ n)) (physicalSource Z ζ (r.u (θ n)) (f n) 0))
    (hi : ∀ n, LocallyIntegrableOn (f n) (ball 0 L))
    (bounds : DipoleBounds L (fun n => chartPi1 (f n))) :
    ∃ g : Chart d → ℂ, LocallyIntegrableOn g (ball 0 L) ∧
      (g =o[𝓝 0] fun z => radius z ^ (2:ℝ)) ∧
      WeakPoissonOn (ball 0 L) (chartPi1 a) (physicalSource Z ζ (chartPi1 a) g 0) := by
  let F := fun n => chartPi1 (f n)
  obtain ⟨⟨hf,B,hB⟩,cap⟩ := bounds
  obtain ⟨v,y,hy,tail⟩ := tail_means (fun j => (hf j).toLp (F j)) B hB
  obtain ⟨g,agree,small⟩ := cap_limit F hf tail hy cap
  have hg : LocallyIntegrableOn g (ball 0 L) := by
    let : IsFiniteMeasure (volume.restrict (ball (0 : Chart d) L)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact IntegrableOn.locallyIntegrableOn (((Lp.memLp v).integrable (by norm_num)).congr agree.symm)
  refine ⟨g,hg,small,?_⟩
  let Ω := ball (0 : Chart d) L
  let u := fun n => chartPi1 (r.u (θ n))
  let C := pi1Const * r.B
  have raw (n : ℕ) : ContinuousOn (r.u (θ n)) Ω :=
    (r.equi.continuousOn _).mono ball_subset_closedBall
  have ct (n : ℕ) : ContinuousOn (u n) Ω := theoremJ_pi1_continuousOn d L _ hL (raw n)
  have meas (n : ℕ) : AEStronglyMeasurable (u n) (volume.restrict Ω) :=
    (ct n).aestronglyMeasurable measurableSet_ball
  have bd (n : ℕ) : ∀ᵐ z ∂volume.restrict Ω, ‖u n z‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact chartPi1_norm_le _ z fun dir =>
      r.bound _ _ (ball_subset_closedBall (theoremJ_sphere_point_mem_ball hz dir))
  have lim : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun n => u n z) atTop (𝓝 (chartPi1 a z)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact tendsto_chartPi1 (a := a) (B := r.B) raw
      (fun _ _ h => r.bound _ _ (ball_subset_closedBall h))
      (fun _ h => ha.point _ (ball_subset_closedBall h)) hz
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
    rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
    unfold poles
    nlinarith only [mul_nonneg (abs_nonneg Z) hy,mul_nonneg (abs_nonneg ζ) hx]
  intro φ hφ hc hs
  have split (v q : Chart d → ℂ) (hv : ContinuousOn v Ω) (hq : LocallyIntegrableOn q Ω) :
      (∫ z in Ω, φ z • physicalSource Z ζ v q 0 z) =
        (∫ z in Ω, φ z • p z • v z) + (∫ z in Ω, φ z • q z) := by
    have test {w : Chart d → ℂ} (hw : IntegrableOn w (tsupport φ)) :
        IntegrableOn (fun z => φ z • w z) Ω := by
      refine (hw.continuousOn_smul hφ.continuous.continuousOn hc).of_forall_sdiff_eq_zero
        measurableSet_ball fun z hz => ?_
      rw [image_eq_zero_of_notMem_tsupport hz.2,zero_smul]
    have pp := test ((ip.mono_set hs).smul_continuousOn (hv.mono hs) hc)
    have qq := test (hq.integrableOn_compact_subset hs hc)
    simp only [physicalSource,Pi.zero_apply,add_zero,smul_add,p]
    exact integral_add pp qq
  have lhs := theoremJ_tendsto_setIntegral_smul measurableSet_ball (laplacian_smooth hφ).continuous
    (hc.mono' (fun _ hz => laplacian_tsupport φ (subset_tsupport _ hz)))
    ((laplacian_tsupport φ).trans hs) meas
    (TheoremJSourceConvergent.integrableOn_const_ball C).locallyIntegrableOn bd lim
  have rhs := theoremJ_tendsto_setIntegral_smul measurableSet_ball hφ.continuous hc hs
    (vn := fun n z => p z • u n z) (v := fun z => p z • chartPi1 a z)
    (G := fun z => ‖p z‖ * C)
    (fun n => pm.aestronglyMeasurable.smul (meas n))
    (IntegrableOn.locallyIntegrableOn (ip.norm.mul_const C))
    (fun n => (bd n).mono fun z hz => (norm_smul _ _).le.trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
    (lim.mono fun z hz => hz.const_smul _)
  rw [split _ _ (theoremJ_pi1_continuousOn d L a hL (ha.cont.mono ball_subset_closedBall)) hg]
  -- The weak limit of each test is determined before choosing any averages.
  have law (n : ℕ) := hW d Z ζ L _ _ hL (raw n) (hi n) (eq n) φ hφ hc hs
  have identity (n : ℕ) :
      (∫ z in Ω, φ z • F n z) =
        (-1/2:ℝ) • (∫ z in Ω, laplacian φ z • u n z) - (∫ z in Ω, φ z • p z • u n z) := by
    have e := law n
    rw [split _ _ (ct n) (hI d L _ hL (hi n))] at e
    dsimp only [u,F,Ω] at e ⊢
    rw [e,smul_smul,show (-1/2:ℝ) * (-2) = 1 by norm_num,one_smul,add_sub_cancel_left]
  have tv := ((lhs.const_smul (-1/2:ℝ)).sub rhs).congr'
    (Eventually.of_forall fun n => (identity n).symm)
  have value := test_limit F hf tail hy φ hφ.continuous hc tv
  have weak : Tendsto (fun n => ∫ z in Ω, φ z • F n z) atTop
      (𝓝 (∫ z in Ω, φ z • g z)) := by
    have e : (∫ z in Ω, φ z • g z) = ∫ z in Ω, φ z • v z :=
      integral_congr_ae (agree.mono fun z hz => congrArg (fun w : ℂ => φ z • w) hz)
    rw [e,← value]
    exact tv
  refine tendsto_nhds_unique lhs (((rhs.add weak).const_smul (-2:ℝ)).congr'
    (.of_forall fun n => ?_))
  have proj := law n
  rw [split _ _ (ct n) (hI d L _ hL (hi n))] at proj
  exact proj.symm

end ThermalCrystals.Ground.JOrigin
