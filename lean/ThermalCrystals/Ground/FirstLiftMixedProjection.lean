import ThermalCrystals.Ground.FirstLiftMixedInverse
import ThermalCrystals.Ground.G1PhysicalShellLift
import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar

/-! # Normalized angular projection of both inverse-radius source costs -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open AxisBootstrap
open private stronglyMeasurable_g1UngaugedProjection from ThermalCrystals.Ground.G1PhysicalShellLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem firstLift_ball_lift (d : ℕ) (a : Fin (2*d+1)) (R : ℝ)
    (Y : Set Phys) {v : Phys × Phys → H} (hv : StronglyMeasurable v) :
    let A := {X : PartialWaveSpace d | 0 ≤ ‖X‖ ∧ ‖X‖ ≤ R} ×ˢ Y
    let B := {x : Phys | 0 ≤ ‖x‖ ∧ ‖x‖ ≤ R} ×ˢ Y
    (∫⁻ z in A, ‖degreeLift d a v z‖ₑ^2) ≤ partialWaveArea d * (∫⁻ z in B, ‖v z‖ₑ^2) := by
  intro A B
  have hg : StronglyMeasurable (degreeLift d a v) := stronglyMeasurable_g1UngaugedProjection d a hv
  dsimp only [A,B]
  rw [Measure.volume_eq_prod (PartialWaveSpace d) Phys,← Measure.prod_restrict]
  rw [Measure.volume_eq_prod Phys Phys,← Measure.prod_restrict]
  rw [lintegral_prod_symm _ (hg.eNorm.pow_const 2).aemeasurable,
    lintegral_prod_symm _ (hv.eNorm.pow_const 2).aemeasurable,
    ← lintegral_const_mul' _ _ (partialWaveArea_ne_top d)]
  apply lintegral_mono
  intro y
  exact liftedSource_shell_projection_holds H d a (fun x => v (x,y))
    (hv.comp_measurable measurable_prodMk_right) 0 R

private theorem firstLift_inverse_on_sphere (d : ℕ) (a : Fin (2*d+1)) (R : ℝ)
    (Y : Set Phys) (f : Phys × Phys → H) :
    let U := (ball (0 : Phys) R \ {0}) ×ˢ Y
    let V := (ball (0 : PartialWaveSpace d) R \ {0}) ×ˢ Y
    ∀ z ∈ V, degreeLift d a (U.indicator (fun p => ‖p.1‖⁻¹ • f p)) z =
      ‖z.1‖⁻¹ • degreeLift d a f z := by
  intro U V z hz
  have hx : z.1 ≠ 0 := fun e => hz.1.2 (by simp [e])
  have eq (ω : sphere (0 : Phys) 1) : ‖‖z.1‖ • (ω : Phys)‖ = ‖z.1‖ := by
    rw [norm_smul,norm_norm,norm_eq_of_mem_sphere ω,mul_one]
  have inside (ω : sphere (0 : Phys) 1) : (‖z.1‖ • (ω : Phys),z.2) ∈ U := by
    refine ⟨⟨mem_ball_zero_iff.mpr ((eq ω).trans_lt (mem_ball_zero_iff.mp hz.1.1)),?_⟩,hz.2⟩
    intro h
    have h0 : ‖z.1‖ • (ω : Phys) = 0 := h
    have bad := eq ω
    rw [h0,norm_zero] at bad
    exact (norm_ne_zero_iff.mpr hx) bad.symm
  unfold degreeLift
  rw [smul_comm (‖z.1‖⁻¹ : ℝ) (‖z.1‖⁻¹^d : ℝ)]
  apply congrArg ((‖z.1‖⁻¹^d : ℝ) • ·)
  unfold angCoeff
  rw [← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ (fun ω => ?_)
  dsimp only; rw [indicator_of_mem (inside ω)]
  simp only [eq ω,smul_comm (‖z.1‖⁻¹ : ℝ)]

/-- The inverse-radius estimate transfers without a degree-dependent
loss of powers of the shell radius. Only the fixed area factor occurs.
Apply this to each member of the receiver/dilation pair. -/
theorem firstLift_inverse_projection {R : ℝ} {Y : Set Phys} (hy : MeasurableSet Y)
    (f : Phys × Phys → H) {A : ℝ} (d : ℕ) (a : Fin (2*d+1)) :
    let U := (ball (0 : Phys) R \ {0}) ×ˢ Y
    let V := (ball (0 : PartialWaveSpace d) R \ {0}) ×ˢ Y
    let w := fun z : PartialWaveSpace d × Phys => ‖z.1‖⁻¹ • degreeLift d a f z
    (MemLp (fun z => ‖z.1‖⁻¹ • f z) 2 (volume.restrict U) ∧
      (∫⁻ z in U, ‖‖z.1‖⁻¹ • f z‖ₑ^2) ≤ ENNReal.ofReal A) →
    MemLp w 2 (volume.restrict V) ∧
      (∫⁻ z in V, ‖w z‖ₑ^2) ≤ partialWaveArea d * ENNReal.ofReal A := by
  intro U V w src
  let p := fun z : Phys × Phys => ‖z.1‖⁻¹ • f z
  have hu : MeasurableSet U := (measurableSet_ball.diff (measurableSet_singleton _)).prod hy
  have hv : MeasurableSet V := (measurableSet_ball.diff (measurableSet_singleton _)).prod hy
  have mem : MemLp (U.indicator p) 2 volume := (memLp_indicator_iff_restrict hu.nullMeasurableSet).mpr src.1
  let v := mem.aestronglyMeasurable.mk (U.indicator p)
  have sm : StronglyMeasurable v := mem.aestronglyMeasurable.stronglyMeasurable_mk
  have rep : U.indicator p =ᵐ[volume] v := mem.aestronglyMeasurable.ae_eq_mk
  have eq : degreeLift d a v =ᵐ[volume.restrict V] w := by
    filter_upwards [ae_restrict_mem hv,
      ae_restrict_of_ae (degreeLift_congr_ae (d := d) a rep)] with z hz e
    exact e.symm.trans (firstLift_inverse_on_sphere d a R Y f z hz)
  have project : StronglyMeasurable (degreeLift d a v) := stronglyMeasurable_g1UngaugedProjection d a sm
  have meas : AEStronglyMeasurable w (volume.restrict V) := project.aestronglyMeasurable.congr eq
  have full : (∫⁻ z, ‖v z‖ₑ^2) ≤ ENNReal.ofReal A := by
    have raw : (∫⁻ z, ‖v z‖ₑ^2) = ∫⁻ z, U.indicator (fun q => ‖p q‖ₑ^2) z := by
      apply lintegral_congr_ae
      filter_upwards [rep] with z h
      rw [← h]
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz,indicator_of_mem hz]
      · simp [indicator_of_notMem hz]
    rw [raw,lintegral_indicator hu]
    exact src.2
  have result : (∫⁻ z in V, ‖w z‖ₑ^2) ≤ partialWaveArea d * ENNReal.ofReal A := by
    have sub : V ⊆ {X : PartialWaveSpace d | 0 ≤ ‖X‖ ∧ ‖X‖ ≤ R} ×ˢ Y :=
      fun z hz => ⟨⟨norm_nonneg _,(mem_ball_zero_iff.mp hz.1.1).le⟩,hz.2⟩
    have repl : (∫⁻ z in V, ‖w z‖ₑ^2) = ∫⁻ z in V, ‖degreeLift d a v z‖ₑ^2 :=
      lintegral_congr_ae (eq.mono fun z h => congrArg (fun u : H => ‖u‖ₑ ^ 2) h.symm)
    rw [repl]
    refine ((lintegral_mono_set sub).trans (firstLift_ball_lift d a R Y sm)).trans ?_
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans full
  exact ⟨(memLp_two_iff_lintegral meas).mpr
    (result.trans_lt (ENNReal.mul_lt_top (partialWaveArea_ne_top d).lt_top ENNReal.ofReal_lt_top)),result⟩

end ThermalCrystals.Ground