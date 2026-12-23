module

public import ThermalCrystals.Ground.AxisBootstrapKernelJets

/-! # Full multilinear derivatives and local bounds for the smoothed source -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem measurable_jet {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) {μ : Measure (Chart d)} {u : Chart d → E}
    (hu : AEStronglyMeasurable u μ) (a : ℝ) (k : ℕ) (w : Chart d) :
    AEStronglyMeasurable (fun z => (kernelJet φ a k w z).smulRight (u z)) μ := by
  let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin k => Chart d) E
  exact (L.continuous.comp continuous_fst |>.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((kernelJet_continuous hφ a k w).aestronglyMeasurable.prodMk hu)

private theorem integrable_jet {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {μ : Measure (Chart d)} {u : Chart d → E} (hu : Integrable u μ) {a : ℝ} (ha : 0≤a)
    (k : ℕ) (w : Chart d) :
    Integrable (fun z => (kernelJet φ a k w z).smulRight (u z)) μ := by
  apply (hu.norm.const_mul (a^(dimension d+k)*jetBound φ k)).mono'
    (measurable_jet hφ hu.aestronglyMeasurable a k w)
  filter_upwards with z
  rw [ContinuousMultilinearMap.norm_smulRight]
  exact mul_le_mul_of_nonneg_right (kernelJet_norm_le hφ hc ha k w z) (norm_nonneg _)

private theorem average_taylor {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {Ω : Set (Chart d)} {u : Chart d → E} (hu : IntegrableOn u Ω) {a : ℝ} (ha : 0≤a) :
    HasFTaylorSeriesUpTo ∞ (average Ω φ a u)
      (fun w k => ∫ z in Ω, (kernelJet φ a k w z).smulRight (u z)) := by
  apply hasFTaylorSeriesUpToOn_univ_iff.mp
  apply hasFTaylorSeriesUpToOn_integral_of_le_bound (F := fun w z => scaledTest φ a w z • u z)
    (p := fun w z k => (kernelJet φ a k w z).smulRight (u z))
    (bound := fun k z => a^(dimension d+k)*jetBound φ k*‖u z‖) isOpen_univ
  · exact fun w _ k _ => measurable_jet hφ hu.aestronglyMeasurable a k w
  · filter_upwards with z w _ k hk
    rw [ContinuousMultilinearMap.norm_smulRight]
    exact mul_le_mul_of_nonneg_right (kernelJet_norm_le hφ hc ha k w z) (norm_nonneg _)
  · exact fun k _ => hu.norm.const_mul _
  · filter_upwards with z
    have hf : ContDiff ℝ ∞ (fun w => scaledTest φ a w z • u z) :=
      (contDiff_const.mul (hφ.comp ((contDiff_id.sub contDiff_const).const_smul a))).smul contDiff_const
    have he : ftaylorSeries ℝ (fun w => scaledTest φ a w z • u z) =
        (fun w k => (kernelJet φ a k w z).smulRight (u z)) := by
      funext w k
      exact scaledTest_smul_iteratedFDeriv hφ a k w z (u z)
    exact he ▸ hf.ftaylorSeries.hasFTaylorSeriesUpToOn univ

/-- Compact smooth kernels produce smooth averages of integrable functions. -/
theorem average_smooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {Ω : Set (Chart d)} {u : Chart d → E} (hu : IntegrableOn u Ω) {a : ℝ} (ha : 0≤a) :
    ContDiff ℝ ∞ (average Ω φ a u) := (average_taylor hφ hc hu ha).contDiff

/-- The derivative of the average is the integral of the corresponding kernel derivative. -/
theorem average_jet {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {Ω : Set (Chart d)} {u : Chart d → E} (hu : IntegrableOn u Ω) {a : ℝ} (ha : 0≤a)
    (k : ℕ) (w : Chart d) :
    iteratedFDeriv ℝ k (average Ω φ a u) w = ∫ z in Ω, (kernelJet φ a k w z).smulRight (u z) :=
  ((average_taylor hφ hc hu ha).eq_iteratedFDeriv (by simp) w).symm

/-- The complete operator norm of the k-th derivative costs a^k, at inverse radius a.
Only the source mass on the local ball enters the bound. -/
theorem average_jet_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hzero : ∀ z, 1≤‖z‖ → φ z=0) {Ω : Set (Chart d)} {u : Chart d → E}
    (hu : IntegrableOn u Ω) {a : ℝ} (ha : 0<a) (k : ℕ) (w : Chart d) :
    ‖iteratedFDeriv ℝ k (average Ω φ a u) w‖ ≤
      a^(dimension d+k)*jetBound φ k*∫ z in ball w (2*a⁻¹), ‖u z‖ ∂volume.restrict Ω := by
  rw [average_jet hφ hc hu ha.le]
  let F := fun z => (kernelJet φ a k w z).smulRight (u z)
  have hF := integrable_jet hφ hc hu ha.le k w
  have hz (z : Chart d) (hn : z∉ball w (2*a⁻¹)) : F z=0 := by
    ext v
    simp [F,kernelJet_zero hzero ha k w z hn]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz (μ := volume.restrict Ω),← integral_const_mul]
  refine (norm_integral_le_integral_norm F).trans (integral_mono hF.norm.integrableOn
    (hu.norm.integrableOn.const_mul _) ?_)
  intro z
  dsimp only [F]
  rw [ContinuousMultilinearMap.norm_smulRight]
  exact mul_le_mul_of_nonneg_right (kernelJet_norm_le hφ hc ha.le k w z) (norm_nonneg _)

end ThermalCrystals.Ground.AxisBootstrap
