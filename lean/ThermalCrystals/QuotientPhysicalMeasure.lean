import ThermalCrystals.QuotientLocalGauge
import ThermalCrystals.ProbeFree

/-! Pulling a probability-cell field back to a physical fundamental window
multiplies the measure by |det A|. Physical unit orbitals carry its inverse
square root, while the quotient of two equally normalized orbitals is unchanged. -/
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
local instance quotientPhysicalCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
namespace ThermalCrystals.Quotient

theorem map_lift_window (L : Lattice) (a : Fin 3 → ℝ) :
    Measure.map (L.lift (id : Cell → Cell)) (volume.restrict (chartWindow L a)) =
      ENNReal.ofReal L.vol • μcell := by
  have hsub : chartWindow L a ⊆ fromCoord L '' Icc a (fun i => a i+1) := by
    intro x hx
    exact ⟨toCoord L x, ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩, fromCoord_toCoord L x⟩
  have hfin := measure_mono hsub |>.trans_lt
    ((isCompact_Icc.image (continuous_fromCoord L)).measure_lt_top (μ := (volume : Measure Phys)))
  let ν := (volume : Measure Phys).restrict (chartWindow L a)
  have : IsFiniteMeasure ν :=
    ⟨by change volume.restrict (chartWindow L a) univ < ⊤; simpa using hfin⟩
  ext s hs
  let t := L.lift (id : Cell → Cell) ⁻¹' s
  have ht : MeasurableSet t := hs.preimage (measurable_liftId L)
  have h := integral_lift_window L a (s.indicator (fun _ => (1:ℂ)))
  have he : L.lift (s.indicator (fun _ => (1:ℂ))) = t.indicator (fun _ => (1:ℂ)) := by
    funext x
    by_cases hx : L.lift id x ∈ s
    · exact (indicator_of_mem hx _).trans (indicator_of_mem (s := t) hx (fun _ => (1 : ℂ))).symm
    · exact (indicator_of_notMem hx _).trans (indicator_of_notMem (s := t) hx (fun _ => (1 : ℂ))).symm
  rw [he,integral_indicator_const _ ht,integral_indicator_const _ hs] at h
  simp only [Complex.real_smul, mul_one] at h
  have hr := congrArg Complex.re h
  rw [Measure.map_apply (measurable_liftId L) hs, smul_apply, smul_eq_mul]
  change ν t = ENNReal.ofReal L.vol * μcell s
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν t)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μcell s))).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (vol_pos L).le]
  simpa [measureReal_def,ν] using hr

/-- Cell L² vectors and their normalized Fourier derivatives genuinely lift to
L² on every physical chart window, including a.e. representatives. -/
theorem memLp_lift_window {F : Cell → ℂ} {p : ℝ≥0∞} (hF : MemLp F p μcell)
    (L : Lattice) (a : Fin 3 → ℝ) : MemLp (L.lift F) p (volume.restrict (chartWindow L a)) := by
  have h := hF.smul_measure (c := ENNReal.ofReal L.vol) ENNReal.ofReal_ne_top
  rw [← map_lift_window L a] at h
  exact h.comp_of_map (measurable_liftId L).aemeasurable

end ThermalCrystals.Quotient
