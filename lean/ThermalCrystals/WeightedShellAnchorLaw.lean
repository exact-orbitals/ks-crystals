module

public import ThermalCrystals.WeightedShellAnchors
public import ThermalCrystals.WeightedShellLongGibbs
public import ThermalCrystals.L2Norm

/-! # The averaged density of the replacing orbitals as a probability measure on `ℝ³` -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Interacting
open CubePartition Spectator

/-- The averaged density of the orbitals is the image of a probability measure on a ball of `ℝ³`
about the centre of the cube. -/
theorem WeightedCubeAnchors.lifted_law {S : Lattice} {s : Fin 2} {y v : Phys} {h : ℝ} {J : ℕ}
    (Q : WeightedCubeAnchors S s (y+v) h J) (hJ : 0 < J) (hh : 0 ≤ h)
    (fit : 4*h < greenInjectivityRadius S) :
    ∃ P : Measure Phys, IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, z ∈ closedBall v (4*h)) ∧
      ∀ f : Cell → ℝ≥0∞, Measurable f →
        (∫⁻ z, f (greenProjection S (y+z)) ∂P) =
        (J:ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ t, ENNReal.ofReal (‖Q.g i t‖^2) * f t.1 ∂spaceSpinMeasure S := by
  obtain ⟨_,L,mL,_,right⟩ := Crowding.windowCutoff_lift S (y+v) (by positivity : 0 ≤ 4*h) fit
  let d := fun (i : Fin J) (t : Cell × Fin 2) => ENNReal.ofReal (‖Q.g i t‖^2)
  let μ := fun i => (spaceSpinMeasure S).withDensity (d i)
  let liftPos := fun t : Cell × Fin 2 => L t.1 - y
  have ml : Measurable liftPos := (mL.comp measurable_fst).sub_const y
  have md (i) : Measurable (d i) := ((Lp.stronglyMeasurable (Q.g i)).measurable.norm.pow_const 2).ennreal_ofReal
  have supported (i) : ∀ᵐ t ∂μ i, t.1 ∈ Q.support i := by
    apply (ae_withDensity_iff (md i)).mpr
    filter_upwards [Q.vanishes i] with t vanish nz
    by_contra off
    exact nz (by simp [d, vanish off])
  have chart (i) : ∀ᵐ t ∂μ i, greenProjection S (y + liftPos t) = t.1 ∧ liftPos t ∈ closedBall v (4*h) := by
    filter_upwards [supported i] with t ht
    obtain ⟨proj,ball⟩ := right _ (Q.subset_ball i ht)
    constructor
    · simpa [liftPos, add_sub_cancel_left, add_comm] using proj
    · rw [mem_closedBall, dist_eq_norm] at ball ⊢
      simpa only [liftPos, sub_sub] using ball
  have mass (i) : μ i univ = 1 := by
    change (spaceSpinMeasure S).withDensity (d i) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa [d,Q.unit i] using lintegral_ofReal_norm_sq_Lp (Q.g i)
  let P := (J:ℝ≥0∞)⁻¹ • ∑ i, (μ i).map liftPos
  have jp : (J:ℝ≥0∞) ≠ 0 := by exact_mod_cast hJ.ne'
  have normJ := ENNReal.inv_mul_cancel jp (ENNReal.natCast_ne_top J)
  refine ⟨P, ⟨?_⟩, ?_, ?_⟩
  · simp [P, Measure.map_apply ml MeasurableSet.univ, mass, normJ]
  · apply Measure.ae_smul_measure
    rw [ae_finsetSum_measure_iff]
    intro i _
    exact (ae_map_iff ml.aemeasurable isClosed_closedBall.measurableSet).mpr ((chart i).mono fun _ h => h.2)
  · intro f mf
    have mproj : Measurable (fun z => f (greenProjection S (y+z))) :=
      mf.comp ((measurable_greenProjection S).comp (measurable_const.add measurable_id))
    rw [lintegral_smul_measure, lintegral_finsetSum_measure]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_map mproj ml]
    calc
      _ = ∫⁻ t, f t.1 ∂μ i := lintegral_congr_ae ((chart i).mono fun _ ht => congrArg f ht.1)
      _ = _ := lintegral_withDensity_eq_lintegral_mul (spaceSpinMeasure S) (md i) (mf.comp measurable_fst)

end ThermalCrystals.Interacting
