import ThermalCrystals.Defs
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A set-mass estimate on the normalized cell gives a strong L^(8/5) bound. -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Solve the distribution inequality from the mass of one superlevel set. -/
private lemma superlevel_algebra {r u D : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (h : (r*u)^(5/2:ℝ) ≤ D*u) : u ≤ D^(2/3:ℝ) * r^(-(5/3):ℝ) := by
  by_cases h0 : u = 0
  · rw [h0]; positivity
  have hup := lt_of_le_of_ne hu (Ne.symm h0)
  have h₁ : r^(5/2:ℝ) * u^(3/2:ℝ) ≤ D := by
    apply le_of_mul_le_mul_right _ hup
    calc
      _ = r^(5/2:ℝ) * (u^(3/2:ℝ)*u^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = (r*u)^(5/2:ℝ) := by rw [←Real.rpow_add hup,Real.mul_rpow hr.le hu]; norm_num
      _ ≤ _ := h
  have h₂ : u^(3/2:ℝ) ≤ D / r^(5/2:ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr
    simpa [mul_comm] using h₁
  have h₃ := Real.rpow_le_rpow (Real.rpow_nonneg hu _) h₂ (by norm_num : 0 ≤ (2/3:ℝ))
  rw [←Real.rpow_mul hu,Real.div_rpow hD (Real.rpow_nonneg hr.le _),←Real.rpow_mul hr.le] at h₃
  norm_num at h₃
  rwa [Real.rpow_neg hr.le,←div_eq_mul_inv]

private lemma tail_eight_fifths {f : Cell → ℝ} (hf : Measurable f) (hi : Integrable f μcell)
    (h0 : ∀ᵐ x ∂μcell, 0 ≤ f x) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ E : Set Cell, MeasurableSet E →
      (∫ x in E, f x ∂μcell)^(5/2:ℝ) ≤ D * μcell.real E)
    {t : ℝ} (ht : 0 < t) :
    μcell.real {x | t < (f x)^(8/5:ℝ)} ≤ D^(2/3:ℝ)*t^(-(25/24):ℝ) := by
  let E := {x | t < (f x)^(8/5:ℝ)}
  have hm : MeasurableSet E := measurableSet_lt measurable_const (hf.pow_const _)
  let r := t^(5/8:ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hb : r * μcell.real E ≤ ∫ x in E, f x ∂μcell := by
    calc
      _ = ∫ _ in E, r ∂μcell := by simp [mul_comm,smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono_ae (integrable_const _) hi.integrableOn
        filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae h0] with x hx hfx
        have h' := Real.rpow_le_rpow ht.le (le_of_lt (show t < (f x)^(8/5:ℝ) from hx))
          (by norm_num : 0 ≤ (5/8:ℝ))
        rw [←Real.rpow_mul hfx] at h'
        simpa only [show (8/5:ℝ)*(5/8)=1 from by norm_num,Real.rpow_one] using h'
  have hru := (Real.rpow_le_rpow (mul_nonneg hr.le measureReal_nonneg) hb (by norm_num : 0 ≤ (5/2:ℝ))).trans (h E hm)
  have h' := superlevel_algebra hr measureReal_nonneg hD hru
  change _ ≤ D^(2/3:ℝ)*(t^(5/8:ℝ))^(-(5/3):ℝ) at h'
  rw [←Real.rpow_mul ht.le] at h'
  simpa only [show (5/8:ℝ)* -(5/3) = -(25/24) from by norm_num] using h'

private lemma moment_bound {f : Cell → ℝ} (hf : Measurable f) (hi : Integrable f μcell)
    (h0 : ∀ᵐ x ∂μcell, 0 ≤ f x) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ E : Set Cell, MeasurableSet E →
      (∫ x in E, f x ∂μcell)^(5/2:ℝ) ≤ D * μcell.real E) :
    ∫⁻ x, ENNReal.ofReal ((f x)^(8/5:ℝ)) ∂μcell ≤ ENNReal.ofReal (1+24*D^(2/3:ℝ)) := by
  let A := D^(2/3:ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg hD _
  let T (t : ℝ) := μcell {x | t < (f x)^(8/5:ℝ)}
  rw [lintegral_eq_lintegral_meas_lt μcell (h0.mono fun x hx => Real.rpow_nonneg hx _) (hf.pow_const _).aemeasurable]
  change ∫⁻ t in Ioi 0, T t ≤ _
  have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext x; simp
  rw [hsplit]
  apply (lintegral_union_le T _ _).trans
  have hlow : ∫⁻ t in Ioc (0:ℝ) 1, T t ≤ 1 := by
    calc
      _ ≤ ∫⁻ _t in Ioc (0:ℝ) 1, (1:ℝ≥0∞) := lintegral_mono (fun t => (measure_mono (subset_univ _)).trans_eq (measure_univ : μcell univ = 1))
      _ = 1 := by simp [Real.volume_Ioc]
  have hh : ∫⁻ t in Ioi (1:ℝ), T t ≤ ENNReal.ofReal (24*A) := by
    have hI : IntegrableOn (fun t : ℝ => A * t^(-(25/24):ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(25/24:ℝ) < -1) zero_lt_one).const_mul A
    calc
      _ ≤ ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (A*t^(-(25/24):ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
        rw [show T t = ENNReal.ofReal (μcell.real {x | t < (f x)^(8/5:ℝ)}) from (ofReal_measureReal (μ := μcell) (s := _) (measure_ne_top μcell _)).symm]
        exact ENNReal.ofReal_le_ofReal (tail_eight_fifths hf hi h0 hD h (zero_lt_one.trans ht))
      _ = ENNReal.ofReal (∫ t in Ioi (1:ℝ), A*t^(-(25/24):ℝ)) := by
        apply (ofReal_integral_eq_lintegral_ofReal hI _).symm
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
        exact mul_nonneg hA (Real.rpow_nonneg (zero_le_one.trans ht.le) _)
      _ = _ := by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        congr 1
        norm_num
        ring
  apply (add_le_add hlow hh).trans_eq
  rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hA),ENNReal.ofReal_one]

/-- A power-five-halves set-mass bound implies a genuine strong eight-fifths
norm bound, with constants for probability Haar measure. The function may be
given as an arbitrary a.e. representative. -/
theorem strongLp_of_set_mass {f : Cell → ℝ} (hi : Integrable f μcell)
    (h0 : ∀ᵐ x ∂μcell, 0 ≤ f x) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ E : Set Cell, MeasurableSet E →
      (∫ x in E, f x ∂μcell)^(5/2:ℝ) ≤ D * μcell.real E) :
    MemLp f (ENNReal.ofReal (8/5:ℝ)) μcell ∧
      lpNorm f (ENNReal.ofReal (8/5:ℝ)) μcell ≤ (1+24*D^(2/3:ℝ))^(5/8:ℝ) := by
  let F := hi.1.mk f
  have he : f =ᵐ[μcell] F := hi.1.ae_eq_mk
  have hF0 : ∀ᵐ x ∂μcell, 0 ≤ F x := by filter_upwards [he,h0] with x hx h; rwa [←hx]
  have hF : ∀ E : Set Cell, MeasurableSet E →
      (∫ x in E, F x ∂μcell)^(5/2:ℝ) ≤ D * μcell.real E := by
    intro E hm
    rw [← integral_congr_ae (he.filter_mono (ae_mono Measure.restrict_le_self))]
    exact h E hm
  have hmom := moment_bound hi.1.stronglyMeasurable_mk.measurable (hi.congr he) hF0 hD hF
  have heP : (fun x => ‖f x‖^(8/5:ℝ)) =ᵐ[μcell] fun x => (F x)^(8/5:ℝ) := by
    filter_upwards [he,h0] with x hx hpos
    rw [Real.norm_of_nonneg hpos,hx]
  have hnon : ∀ᵐ x ∂μcell, 0 ≤ ‖f x‖^(8/5:ℝ) := .of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hB : ∫⁻ x, ENNReal.ofReal (‖f x‖^(8/5:ℝ)) ∂μcell ≤ ENNReal.ofReal (1+24*D^(2/3:ℝ)) :=
    (lintegral_congr_ae (heP.fun_comp ENNReal.ofReal)).trans_le hmom
  have hI : Integrable (fun x => ‖f x‖^(8/5:ℝ)) μcell := by
    refine ⟨(hi.1.norm.aemeasurable.pow_const _).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal hnon).2 (hB.trans_lt ENNReal.ofReal_lt_top)
  have hp : (ENNReal.ofReal (8/5:ℝ)).toReal = 8/5 := ENNReal.toReal_ofReal (by norm_num)
  have hn : ENNReal.ofReal (8/5:ℝ) ≠ 0 := by norm_num
  have hI' : (∫ x, ‖f x‖^(8/5:ℝ) ∂μcell) ≤ 1+24*D^(2/3:ℝ) := by
    rw [←ofReal_integral_eq_lintegral_ofReal hI hnon] at hB
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB
  constructor
  · apply (integrable_norm_rpow_iff hi.1 hn ENNReal.ofReal_ne_top).mp
    rwa [hp]
  · rw [lpNorm_eq_integral_norm_rpow_toReal hn ENNReal.ofReal_ne_top hi.1,hp]
    have hpow := Real.rpow_le_rpow (integral_nonneg_of_ae hnon) hI' (by norm_num : (0:ℝ) ≤ 5/8)
    norm_num only [show ((8/5:ℝ))⁻¹ = 5/8 from by norm_num]
    exact hpow

/-- Spectral application to the square of a real normalized-cell orbital. -/
theorem ground_square_strongLp {g : Cell → ℝ} (hg : MemLp g 2 μcell) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ E : Set Cell, MeasurableSet E →
      (∫ x in E, (g x)^2 ∂μcell)^(5/2:ℝ) ≤ D * μcell.real E) :
    MemLp (fun x => (g x)^2) (ENNReal.ofReal (8/5:ℝ)) μcell ∧
    lpNorm (fun x => (g x)^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ (1+24*D^(2/3:ℝ))^(5/8:ℝ) :=
  strongLp_of_set_mass hg.integrable_sq (.of_forall fun _ => sq_nonneg _) hD h

end ThermalCrystals.GridMinimizer
