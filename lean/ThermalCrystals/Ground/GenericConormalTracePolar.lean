import ThermalCrystals.Ground.GenericConormalTrace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Log-radius Jacobian for the physical normalized shell norms -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.ColumnEngine

/-- Exponential change of variables for extended nonnegative energies on the entire
positive ray, without a finiteness assumption. -/
theorem lintegral_log_change (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), f r) = ∫⁻ s, ENNReal.ofReal (Real.exp s)*f (Real.exp s) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) MeasurableSet.univ
    (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt) Real.exp_injective.injOn f
  simpa only [image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _),Measure.restrict_univ] using h

/-- Null exceptional radii for physical spherical slices are also null in log radius. -/
theorem ae_exp_of_ae {P : ℝ → Prop} (hP : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r) :
    ∀ᵐ s ∂(volume : Measure ℝ), P (Real.exp s) := by
  obtain ⟨N,hsub,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have h := lintegral_log_change (N.indicator (1:ℝ → ℝ≥0∞))
  rw [lintegral_indicator_one hm,hz] at h
  have hmeas : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp s)*N.indicator (1:ℝ → ℝ≥0∞) (Real.exp s)) :=
    (ENNReal.measurable_ofReal.comp Real.measurable_exp).mul ((measurable_one.indicator hm).comp Real.measurable_exp)
  filter_upwards [(lintegral_eq_zero_iff hmeas).mp h.symm] with s hs
  by_contra hp
  have hn : Real.exp s ∈ N := hsub hp
  simp only [indicator_of_mem hn,Pi.one_apply,mul_one,Pi.zero_apply,ENNReal.ofReal_eq_zero,
    not_le.mpr (Real.exp_pos s)] at hs

/-- An almost-everywhere log-radius bound transfers to almost every positive physical
radius, with the usual Lebesgue measure dr. -/
theorem ae_pos_of_ae_exp {P : ℝ → Prop} (h : ∀ᵐ s ∂(volume : Measure ℝ), P (Real.exp s)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r := by
  obtain ⟨N,hsub,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) hm
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn (fun _ => (1:ℝ≥0∞))
  have hnull : volume (Real.exp '' N) = 0 := by
    simpa only [lintegral_const,Measure.restrict_apply_univ,one_mul,Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure] using hj
  have hae : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ Real.exp '' N := by
    rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using hnull
  filter_upwards [ae_restrict_of_ae hae,ae_restrict_mem measurableSet_Ioi] with r hr hr0
  by_contra hp
  exact hr ⟨Real.log r,hsub (by change ¬P (Real.exp (Real.log r)); simpa only [Real.exp_log hr0] using hp),Real.exp_log hr0⟩

/-- The Jacobian of dx with respect to ds dω for x=exp(s)ω in three dimensions. -/
theorem lintegral_log_polar {P : Phys → ℝ≥0∞} (hm : Measurable P) :
    (∫⁻ x, P x) = ∫⁻ s, ENNReal.ofReal ((Real.exp s)^3)*
      ∫⁻ ω : sphere (0:Phys) 1, P (Real.exp s • (ω:Phys)) ∂sphMeasure := by
  rw [lintegral_polar_radial hm,lintegral_log_change]
  apply lintegral_congr
  intro s
  rw [←mul_assoc,←ENNReal.ofReal_mul (Real.exp_pos s).le]
  congr 2
  ring

/-- On the shell t/2 < |x| < 2t the log-angular energy is at most eight times the
normalized physical shell integral. -/
theorem logShell_energy_le {P : Phys → ℝ≥0∞} (hm : Measurable P) (t : ℝ) (ht : 0 < t) :
    (∫⁻ s in Ioo (Real.log t-Real.log 2) (Real.log t+Real.log 2), ∫⁻ ω : sphere (0:Phys) 1,
      P (Real.exp s • (ω:Phys)) ∂sphMeasure) ≤ ENNReal.ofReal (8/t^3) *
      ∫⁻ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, P x := by
  let I := Ioo (Real.log t-Real.log 2) (Real.log t+Real.log 2)
  let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)
  have hρ (s : ℝ) (hs : s ∈ I) : t/2 < Real.exp s ∧ Real.exp s < 2*t := by
    have h := Real.exp_lt_exp.mpr hs.1
    have h' := Real.exp_lt_exp.mpr hs.2
    rw [Real.exp_sub,Real.exp_log ht,Real.exp_log (by norm_num : 0 < (2:ℝ))] at h
    exact ⟨h,by simpa [Real.exp_add,Real.exp_log ht,Real.exp_log (by norm_num : 0 < (2:ℝ)),mul_comm] using h'⟩
  rw [←lintegral_indicator hA,lintegral_log_polar (hm.indicator hA),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with s hs
  obtain ⟨hl,hh⟩ := hρ s hs
  have hain (ω : sphere (0:Phys) 1) : Real.exp s • (ω:Phys) ∈ A := by
    change t/2 < ‖Real.exp s • (ω:Phys)‖ ∧ ‖Real.exp s • (ω:Phys)‖ < 2*t
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_eq_of_mem_sphere ω,mul_one] using And.intro hl hh
  simp only [indicator_of_mem (hain _),←mul_assoc]
  apply le_mul_of_one_le_left' (by
    rw [←ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (show (1:ℝ) ≤ 8/t^3*(Real.exp s)^3 by
      have cm := pow_le_pow_left₀ (by positivity : 0 ≤ t/2) hl.le 3
      field_simp
      nlinarith))

end ThermalCrystals.Ground.ColumnEngine
