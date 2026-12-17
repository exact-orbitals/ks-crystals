import ThermalCrystals.KatoLp
import Common.Analysis.Defs
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Local integrability follows directly from the exact Newton-kernel Kato
condition. The centre point is discarded only as a null singleton. -/
theorem euclidean_kato_locallyIntegrable {V : RealAnalysis.C2WeakGradient.R3 → ℝ} (hV : CoulombSystems.Kato V) :
    LocallyIntegrable V RealAnalysis.C2WeakGradient.vol3 := by
  obtain ⟨r, hr, hbound⟩ := hV.2 1 zero_lt_one
  intro x
  let k : RealAnalysis.C2WeakGradient.R3 → ℝ := fun y => |V y| / dist x y
  have hk0 (y) : 0 ≤ k y := div_nonneg (abs_nonneg _) dist_nonneg
  have hkm : AEStronglyMeasurable k RealAnalysis.C2WeakGradient.vol3 := by
    have hnorm := hV.1.norm
    have hd : Measurable (fun y : RealAnalysis.C2WeakGradient.R3 => dist x y) :=
      (continuous_const.dist continuous_id : Continuous (fun y : RealAnalysis.C2WeakGradient.R3 => dist x y)).measurable
    have hm : AEStronglyMeasurable ((fun y => ‖V y‖) / (fun y => dist x y)) RealAnalysis.C2WeakGradient.vol3 :=
      (hnorm.aemeasurable.div hd.aemeasurable).aestronglyMeasurable
    convert hm using 1
  have hk : IntegrableOn k (Metric.ball x r) RealAnalysis.C2WeakGradient.vol3 := by
    refine ⟨hkm.restrict, ?_⟩
    change (∫⁻ y in Metric.ball x r, ‖k y‖ₑ ∂RealAnalysis.C2WeakGradient.vol3) < ∞
    simp_rw [Real.eNorm_of_nonneg (hk0 _)]
    exact (hbound x).trans_lt (by simp)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  refine (hk.const_mul r).mono' hV.1.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (RealAnalysis.C2WeakGradient.vol3.ae_ne x)] with y hy hne
  have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hne)
  rw [Real.norm_eq_abs]
  change |V y| ≤ r * (|V y| / dist x y)
  calc
    |V y| = dist x y * (|V y| / dist x y) := by field_simp
    _ ≤ r * (|V y| / dist x y) :=
      mul_le_mul_of_nonneg_right (by simpa only [dist_comm] using (Metric.mem_ball.mp hy).le) (hk0 y)
/-- The exact periodic Kato condition transfers to its physical-space lift,
including the a.e. measurability part. -/
theorem kato_physical_lift (L : Lattice) {v : Cell → ℝ} (hv : ThermalCrystals.Kato L v) :
    CoulombSystems.Kato (L.lift v) := by
  let v₀ : Cell → ℝ := hv.1.mk v
  have hvm : Measurable v₀ := hv.1.stronglyMeasurable_mk.measurable
  have hm : Measurable (L.lift v₀) := hvm.comp (measurable_liftId L)
  have he := ae_lift_eq_of_ae L hv.1.ae_eq_mk
  exact ⟨hm.aestronglyMeasurable.congr he.symm, hv.2⟩

/-- A periodic Kato potential is genuinely integrable on the cell. The physical
local estimate is transferred through the existing lattice cell measure identity. -/
theorem kato_integrable (L : Lattice) {v : Cell → ℝ} (hv : ThermalCrystals.Kato L v) :
    Integrable v μcell := by
  let v₀ : Cell → ℝ := hv.1.mk v
  have hvm : Measurable v₀ := hv.1.stronglyMeasurable_mk.measurable
  have he := ae_lift_eq_of_ae L hv.1.ae_eq_mk
  have hloc := euclidean_kato_locallyIntegrable (kato_physical_lift L hv)
  let Q : Set (Fin 3 → ℝ) := Set.pi univ (fun _ => Icc (0 : ℝ) 1)
  have hQ : IsCompact Q := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hK : IsCompact (fromCoord L '' Q) := hQ.image (continuous_fromCoord L)
  have hsub : fromCoord L '' cellCube 0 ⊆ fromCoord L '' Q := by
    apply image_mono
    intro y hy i _
    have hi := hy i
    constructor
    · simpa only [Pi.zero_apply, Int.cast_zero] using hi.1.le
    · simpa only [Pi.zero_apply, Int.cast_zero, zero_add] using hi.2
  have hrepK : IntegrableOn (L.lift v₀) (fromCoord L '' Q) volume :=
    (hloc.integrableOn_isCompact hK).congr (ae_restrict_of_ae he)
  have hint : IntegrableOn (L.lift v₀) (fromCoord L '' cellCube 0) volume :=
    hrepK.mono_set hsub
  have hprod : ENNReal.ofReal |L.A.det| * (∫⁻ θ, ‖v₀ θ‖ₑ ∂μcell) < ∞ := by
    rw [← setLIntegral_lift_cellImage L (0 : Fin 3 → ℤ) hvm.eNorm]
    exact hint.2
  have hfinite : (∫⁻ θ, ‖v₀ θ‖ₑ ∂μcell) < ∞ := by
    by_contra! htop
    have heq : (∫⁻ θ, ‖v₀ θ‖ₑ ∂μcell) = ∞ := top_le_iff.mp htop
    have hdet : ENNReal.ofReal |L.A.det| ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr L.det_ne_zero))
    simp [heq, hdet] at hprod
  have hi₀ : Integrable v₀ μcell := ⟨hvm.aestronglyMeasurable, hfinite⟩
  exact hi₀.congr hv.1.ae_eq_mk.symm
end ThermalCrystals.Uniqueness
