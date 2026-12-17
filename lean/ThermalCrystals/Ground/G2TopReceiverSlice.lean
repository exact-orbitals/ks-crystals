import ThermalCrystals.Ground.G1PhysicalShellLift
import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Receiver slices and the normalized lift of a shell-local row -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open private g1_phys_closedShell_restrict g1_integral_sq_from_lintegral
  from ThermalCrystals.Ground.G1PhysicalShellLift

variable {K : Type*} [NormedAddCommGroup K]

open Classical in
/-- The receiver representative is fixed independently of the first-tag shell. -/
def g2TopSlice (ν : Measure Phys) (f : Phys → K) : Lp K 2 ν :=
  if h : MemLp f 2 ν then h.toLp f else 0

theorem g2TopSlice_coe {ν : Measure Phys} {f : Phys → K} (hf : MemLp f 2 ν) :
    ⇑(g2TopSlice ν f) =ᵐ[ν] f := by
  rw [g2TopSlice, dif_pos hf]
  exact hf.coeFn_toLp

variable [InnerProductSpace ℂ K]

private theorem g2_top_slice_strong [TopologicalSpace.SeparableSpace K]
    {X : Type*} [MeasurableSpace X] {ν : Measure Phys} [SigmaFinite ν]
    {f : X × Phys → K} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x => g2TopSlice ν (fun y => f (x,y))) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace (Lp K 2 ν) := borel _
  have : BorelSpace (Lp K 2 ν) := ⟨rfl⟩
  let A := {x : X | MemLp (fun y => f (x,y)) 2 ν}
  have hA : MeasurableSet A := by
    have h : A = {x | (∫⁻ y, ‖f (x,y)‖ₑ ^ 2 ∂ν) < ⊤} := by
      ext x
      exact memLp_two_iff_lintegral (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    rw [h]
    exact measurableSet_lt (hf.eNorm.pow_const 2).lintegral_prod_right' measurable_const
  apply Measurable.stronglyMeasurable
  apply measurable_of_dist
  intro b
  let I (x : X) := ∫⁻ y, ‖f (x,y) - b y‖ₑ ^ 2 ∂ν
  have hb : StronglyMeasurable (fun z : X × Phys => b z.2) :=
    (Lp.stronglyMeasurable b).comp_measurable measurable_snd
  have hI : Measurable I := ((hf.sub hb).eNorm.pow_const 2).lintegral_prod_right'
  have he : (fun x => dist (g2TopSlice ν (fun y => f (x,y))) b) =
      A.piecewise (fun x => Real.sqrt (I x).toReal) (fun _ => ‖b‖) := by
    funext x
    by_cases hx : x ∈ A
    · have h : MemLp (fun y => f (x,y)) 2 ν := hx
      have hd := h.sub (Lp.memLp b)
      have eq : hd.toLp _ = h.toLp _ - b := by rw [MemLp.toLp_sub h (Lp.memLp b), Lp.toLp_coeFn]
      have hi : I x = ENNReal.ofReal (‖hd.toLp _‖ ^ 2) := lintegral_enorm_sq_eq hd
      rw [piecewise_eq_of_mem _ _ _ hx, g2TopSlice, dif_pos h, dist_eq_norm, hi, eq,
        ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    · have h : ¬MemLp (fun y => f (x,y)) 2 ν := hx
      rw [piecewise_eq_of_notMem _ _ _ hx, g2TopSlice, dif_neg h, dist_zero_left]
  rw [he]
  exact Measurable.piecewise hA hI.ennreal_toReal.sqrt measurable_const

/-- Fubini on the restricted product preserves the exact squared cost and
the original joint row at almost every receiver point. -/
theorem g2_top_slice_mass [TopologicalSpace.SeparableSpace K]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {ν : Measure Phys} [SigmaFinite ν] {f : X × Phys → K} (hf : MemLp f 2 (μ.prod ν)) :
    let F := fun x => g2TopSlice ν (fun y => f (x,y))
    MemLp F 2 μ ∧ (∫ x, ‖F x‖ ^ 2 ∂μ) = (∫ z, ‖f z‖ ^ 2 ∂μ.prod ν) ∧
      ∀ᵐ x ∂μ, ⇑(F x) =ᵐ[ν] fun y => f (x,y) := by
  intro F
  have hi : Integrable (fun z => ‖f z‖ ^ 2) (μ.prod ν) := hf.integrable_norm_pow (by norm_num)
  have hs : ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 ν := by
    filter_upwards [hi.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with x hx hm
    exact (memLp_two_iff_integrable_sq_norm hm).2 hx
  have hm : AEStronglyMeasurable F μ := by
    let g := hf.aestronglyMeasurable.mk f
    have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have he : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] fun y => g (x,y) :=
      Measure.ae_ae_of_ae_prod (p := fun z => f z = g z) hf.aestronglyMeasurable.ae_eq_mk
    refine (g2_top_slice_strong (ν := ν) hg).aestronglyMeasurable.congr ?_
    filter_upwards [hs, he] with x hx hx'
    exact Lp.ext ((g2TopSlice_coe (hx.ae_eq hx')).trans (hx'.symm.trans (g2TopSlice_coe hx).symm))
  have he : (fun x => ‖F x‖ ^ 2) =ᵐ[μ] fun x => ∫ y, ‖f (x,y)‖ ^ 2 ∂ν := by
    filter_upwards [hs] with x hx
    have hz := g1_integral_sq_from_lintegral hx.aestronglyMeasurable
    rw [lintegral_enorm_sq_eq hx, ENNReal.toReal_ofReal (sq_nonneg _)] at hz
    unfold F g2TopSlice
    rw [dif_pos hx]
    exact hz
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 (hi.integral_prod_left.congr he.symm),
    (integral_congr_ae he).trans (integral_prod _ hi).symm, ?_⟩
  exact hs.mono fun _ hx => g2TopSlice_coe hx

/-- Projection on a closed lifted shell requires only the measured open
physical shell. The bound applies to the given representative, even if
its values outside this shell have no measurability properties. -/
theorem g2_top_projection_cost (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (a : Fin (2*k+1)) (Y : Set Phys), MeasurableSet Y →
    ∀ (f : Phys × Phys → K) (t B α : ℝ), 0 < t → t ≤ R/2 → 0 ≤ B →
    let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t} ×ˢ Y
    let L : Set (PartialWaveSpace k × Phys) := g1ClosedShell t ×ˢ Y
    MemLp f 2 (volume.restrict A) →
    t ^ (-(3 : ℝ)) * (∫ z in A, ‖f z‖ ^ 2) ≤ (B * t ^ ((k : ℝ) + α)) ^ 2 →
      MemLp (AxisBootstrap.degreeLift k a f) 2 (volume.restrict L) ∧
      t ^ (-(2*(k:ℝ)+3)) * (∫ z in L, ‖AxisBootstrap.degreeLift k a f z‖ ^ 2) ≤
        (P * B * t ^ α) ^ 2 := by
  obtain ⟨P,hP,hproj⟩ := g1_physical_shell_lift_holds.{0} k R 0 hR le_rfl
  refine ⟨P,hP,?_⟩
  intro K _ _ _ a Y hY f t B α ht htR hB A L hf hc
  let g := hf.aestronglyMeasurable.mk f
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have he : f =ᵐ[volume.restrict A] g := hf.aestronglyMeasurable.ae_eq_mk
  have hc' : t ^ (-(3 : ℝ)) * (∫ z in A, ‖g z‖ ^ 2) ≤ (B * t ^ ((k : ℝ) + α)) ^ 2 := by
    rw [integral_congr_ae (show (fun z => ‖g z‖ ^ 2) =ᵐ[volume.restrict A]
      fun z => ‖f z‖ ^ 2 from he.symm.mono fun _ h => congrArg (fun q => ‖q‖ ^ 2) h)]
    exact hc
  obtain ⟨hm, hb⟩ := hproj K a 0 (by simp) (fun _ => -1) (fun _ => 1)
    measurable_const measurable_const (by simp) (by simp) Y hY g hg t B α ht htR hB
    (hf.ae_eq he) hc'
  have hA : (volume : Measure (Phys × Phys)).restrict (g1ClosedShell t ×ˢ Y) =
      volume.restrict A := by
    unfold A
    rw [Measure.volume_eq_prod Phys Phys, ← Measure.prod_restrict, ← Measure.prod_restrict,
      g1_phys_closedShell_restrict]
  rw [← hA] at he
  have hcl : MeasurableSet (g1ClosedShell t : Set Phys) := measurableSet_Icc.preimage measurable_norm
  have he' : ∀ᵐ z ∂(volume : Measure (Phys × Phys)), z ∈ g1ClosedShell t ×ˢ Y → f z = g z :=
    (ae_restrict_iff' (hcl.prod hY)).1 he
  have heq : g1CutoffLift k a 0 (fun _ => -1) (fun _ => 1) g =ᵐ[volume.restrict L]
      AxisBootstrap.degreeLift k a f := by
    have hL : MeasurableSet L := (measurableSet_Icc.preimage measurable_norm).prod hY
    have hp := Measure.ae_ae_of_ae_prod
      ((AxisBootstrap.quasiMeasurePreserving_sphereMap (d := k)).ae he')
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hL] with z hz hzL
    have hc : angCoeff ⟨k,a⟩ (fun x => g (x,z.2)) ‖z.1‖ =
        angCoeff ⟨k,a⟩ (fun x => f (x,z.2)) ‖z.1‖ := by
      unfold angCoeff
      refine integral_congr_ae (hz.mono fun θ hθ => ?_)
      have hn : ‖‖z.1‖ • (θ : Phys)‖ = ‖z.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere θ, mul_one]
      have hx : ‖z.1‖ • (θ : Phys) ∈ g1ClosedShell t := by
        rw [g1ClosedShell, mem_setOf_eq, hn]
        exact hzL.1
      exact congrArg (Yk ⟨k,a⟩ θ • ·) (hθ ⟨hx, hzL.2⟩).symm
    simp only [g1CutoffLift, AxisBootstrap.degreeLift, hc, zero_mul, Real.exp_zero,
      mul_one, neg_neg, one_smul]
  refine ⟨hm.ae_eq heq, ?_⟩
  rw [integral_congr_ae (show (fun z => ‖AxisBootstrap.degreeLift k a f z‖ ^ 2) =ᵐ[volume.restrict L]
    fun z => ‖g1CutoffLift k a 0 (fun _ => -1) (fun _ => 1) g z‖ ^ 2 from
      heq.symm.mono fun _ h => congrArg (fun q => ‖q‖ ^ 2) h)]
  exact hb

end ThermalCrystals.Ground
