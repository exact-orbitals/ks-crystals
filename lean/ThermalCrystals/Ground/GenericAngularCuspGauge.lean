import ThermalCrystals.Ground.PartialWavePuncture
import ThermalCrystals.Ground.HilbertSobolevCutoff
import ThermalCrystals.Ground.GenericAngularTransverseVelocity

/-! # The Coulomb exponential gauge through its physical pole -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
private abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cuspGauge {n : ℕ} (ζ : ℝ) (x : X n) : ℝ := Real.exp (ζ*‖x‖)
def cuspDirection {n : ℕ} (i : Fin n) (x : X n) : ℝ := x i/‖x‖

theorem cuspDirection_memLp_top {n : ℕ} (i : Fin n) : MemLp (cuspDirection i) ∞ volume := by
  have m := (EuclideanSpace.proj i : X n →L[ℝ] ℝ).continuous.measurable.div continuous_norm.measurable
  refine memLp_top_of_bound m.aestronglyMeasurable 1 (.of_forall fun x => ?_)
  change ‖x i / ‖x‖‖≤1
  rw [Real.norm_eq_abs,abs_div,abs_norm]
  by_cases h : x=0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le x i)

theorem cusp_norm_hasFDerivAt {n : ℕ} {x : X n} (hx : x≠0) :
    HasFDerivAt (fun y : X n => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  apply h.congr_fderiv
  ext
  simp
  field_simp

private theorem gauge_partial {n : ℕ} (ζ : ℝ) {x : X n} (hx : x≠0) (i : Fin n) :
    fderiv ℝ (cuspGauge ζ) x (EuclideanSpace.single i 1) = (ζ*cuspDirection i x)*cuspGauge ζ x := by
  have grad : HasDerivAt (fun r : ℝ => Real.exp (ζ*r)) (Real.exp (ζ*‖x‖)*ζ) ‖x‖ := by
    simpa using (((hasDerivAt_id ‖x‖).const_mul ζ).exp)
  have e := grad.comp_hasFDerivAt x (cusp_norm_hasFDerivAt hx)
  change HasFDerivAt (cuspGauge ζ) _ x at e
  rw [e.fderiv]
  simp [cuspGauge,cuspDirection,EuclideanSpace.inner_single_right,div_eq_mul_inv]
  ring

private theorem smooth_multiplier_on_test {n : ℕ} (m : X n → ℝ)
    (hm : ∀ x≠0, ContDiffAt ℝ ∞ m x) {φ : X n → ℝ} (away : 0∉tsupport φ) :
    ∃ g : X n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x∈tsupport φ, g =ᶠ[𝓝 x] m := by
  obtain ⟨a,pa,ball⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport φ).isOpen_compl.mem_nhds away)
  let B : ContDiffBump (0 : X n) := {
    rIn := a/4, rOut := a/2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let g (x : X n) := (1-B x)*m x
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases h : x=0
    · subst x
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [B.eventuallyEq_one] with x hx
      simp [g,hx]
    exact ((contDiff_const.sub B.contDiff).contDiffAt).mul (hm x h)
  · intro x hx
    have outside : x∉tsupport (⇑B) := by
      rw [B.tsupport_eq]
      intro h
      have dist := Metric.mem_closedBall.mp h
      apply ball (Metric.mem_ball.mpr (dist.trans_lt (show B.rOut<a by dsimp [B]; linarith))) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with t ht
    simp [g,ht]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A scalar multiplier smooth away from the origin satisfies the full Sobolev
product rule when its value and the proposed derivative are in L². -/
theorem weakGradient_smul_off_pole {n : ℕ} (hn : 2≤n) (m : X n → ℝ)
    (smoothM : ∀ x≠0, ContDiffAt ℝ ∞ m x) {dm : Fin n → X n → ℝ}
    (partialM : ∀ x≠0, ∀ i, fderiv ℝ m x (EuclideanSpace.single i 1)=dm i x)
    {u : X n → H} {du : Fin n → X n → H} (mu : MemLp u 2 volume)
    (mdu : ∀ i, MemLp (du i) 2 volume) (weak : HasHilbertWeakGradientN u du)
    (v : MemLp (fun x => m x • u x) 2 volume)
    (d : ∀ i, MemLp (fun x => dm i x • u x + m x • du i x) 2 volume) :
    HasHilbertWeakGradientN (fun x => m x • u x) (fun i x => dm i x • u x + m x • du i x) := by
  apply hasHilbertWeakGradientN_of_offZero hn v d
  intro φ smooth compact away v
  obtain ⟨g,sg,agree⟩ := smooth_multiplier_on_test m smoothM away
  have hw := weak.smooth_smul (mu.locallyIntegrable (by norm_num)) (fun i => (mdu i).locallyIntegrable (by norm_num))
    sg φ smooth compact v
  convert hw using 1
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change fderiv ℝ φ x v • m x • u x = fderiv ℝ φ x v • g x • u x
    by_cases h : x∈tsupport φ
    · rw [(agree x h).self_of_nhds]
    simp [fderiv_of_notMem_tsupport ℝ h]
  · congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases h : x∈tsupport φ
    · have hx : x≠0 := fun he => away (he ▸ h)
      have eqn := (agree x h).self_of_nhds
      have df := (agree x h).fderiv_eq (𝕜:=ℝ)
      simp only [df,eqn,partialM x hx]
    simp only [image_eq_zero_of_notMem_tsupport h,zero_smul]

/-- The true radial exponential has the Cartesian weak product rule across the
Coulomb pole. The weighted input norms are automatic on a compact tag chart. -/
theorem cuspGauge_weakGradient {n : ℕ} (hn : 2≤n) (ζ : ℝ) {u : X n → H} {du : Fin n → X n → H}
    (mu : MemLp u 2 volume) (md : ∀ i, MemLp (du i) 2 volume) (weak : HasHilbertWeakGradientN u du)
    (eu : MemLp (fun x => cuspGauge ζ x • u x) 2 volume)
    (ed : ∀ i, MemLp (fun x => cuspGauge ζ x • du i x) 2 volume) :
    let D := fun i x => (ζ*cuspDirection i x) • (cuspGauge ζ x • u x) + cuspGauge ζ x • du i x
    (∀ i, MemLp (D i) 2 volume) ∧ HasHilbertWeakGradientN (fun x => cuspGauge ζ x • u x) D := by
  intro D
  have mD (i : Fin n) : MemLp (D i) 2 volume :=
    (((cuspDirection_memLp_top i).const_mul ζ).smul eu).add (ed i)
  refine ⟨mD,?_⟩
  have eqn := weakGradient_smul_off_pole hn (cuspGauge ζ)
    (fun x h => (contDiffAt_const.mul (contDiffAt_id.norm ℝ h)).exp)
    (fun x hx i => gauge_partial ζ hx i) mu md weak eu (fun i => by
      simpa only [D,smul_smul] using mD i)
  simpa only [D,smul_smul] using eqn

/-- Compact support in the physical radius supplies the true weighted L² norm
for either sign of the gauge coefficient. -/
theorem cuspGauge_memLp_chart {n : ℕ} (ζ b : ℝ) {u : X n → H} (mu : MemLp u 2 volume)
    (support : ∀ᵐ x ∂volume, b<‖x‖ → u x=0) : MemLp (fun x => cuspGauge ζ x • u x) 2 volume := by
  let C := Real.exp (|ζ| * max 0 b)
  have cg : Continuous (cuspGauge (n:=n) ζ) := Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  apply (mu.norm.const_mul C).mono' (cg.aestronglyMeasurable.smul mu.aestronglyMeasurable)
  filter_upwards [support] with x hs
  change ‖(cuspGauge ζ x) • u x‖ ≤ C * ‖u x‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < cuspGauge ζ x from Real.exp_pos _)]
  by_cases h : b<‖x‖
  · simp [hs h]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  gcongr
  · exact le_abs_self ζ
  · exact (not_lt.mp h).trans (le_max_right ..)

end ThermalCrystals.Ground.ColumnEngine
