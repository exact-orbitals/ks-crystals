module

public import ThermalCrystals.CountConfigurationCutoff
public import ThermalCrystals.CountCollarStatistic
public import ThermalCrystals.ElectronCount

/-! # The strip around the sphere and the average over the radius -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset
open scoped Classical
namespace ThermalCrystals.RadialCountCutoff
open Interacting
variable {N : ℕ}

/-- The strip factor of the cutoff, evaluated in the chart `L` for the electrons in `V`. -/
def chartCollar (V : Set Cell) (L : Cell → Phys) (z : Phys) (r ℓ t : ℝ) (x : SectorConfig N) : ℝ :=
  upperCountCutoff (1/4) (∑ i ∈ univ.filter (fun i => (x i).1 ∈ V),
    collarWeight r ℓ (‖L (x i).1 - z‖ - t))

private theorem chartCollar_retention (V : Set Cell) (L : Cell → Phys) (z : Phys)
    (lo : ℝ) {r ℓ : ℝ} (hr : 0 < r) (hl : 0 < ℓ) (x : SectorConfig N)
    (cap : electronCount V x * (ℓ * ∫ t, collarProfile t) ≤ r/16) :
    3*r/4 ≤ ∫ t in Icc lo (lo+r), (chartCollar V L z r ℓ t x)^2 := by
  let I := Icc lo (lo+r)
  let T := univ.filter (fun i => (x i).1 ∈ V)
  let R := fun i => ‖L (x i).1 - z‖
  let D := fun t => ∑ i ∈ T, collarWeight r ℓ (R i - t)
  have cont : Continuous D := continuous_finsetSum _ fun i _ =>
    (collarWeight_smooth r ℓ).continuous.comp (continuous_const.sub continuous_id)
  have intD : IntegrableOn D I := cont.integrableOn_Icc
  have nn t : 0 ≤ D t := sum_nonneg fun i _ => (collarWeight_range _ _ _).1
  have mean := integral_radius_statistic_le T R collarProfile_integrable
    (fun t => (collarProfile_range t).1.le) hl I intD
    (ae_of_all _ fun t => sum_le_sum fun i _ => (collarWeight_range r ℓ (R i - t)).2)
  have smooth : Continuous (fun t => (upperCountCutoff (1/4) (D t))^2) :=
    ((cap_smooth _).continuous.comp cont).pow 2
  have lower : (∫ t in I, 1 - 4 * D t) ≤ ∫ t in I, (upperCountCutoff (1/4) (D t))^2 := by
    apply integral_mono_ae ((continuous_const.sub (continuous_const.mul cont)).integrableOn_Icc)
      smooth.integrableOn_Icc
    filter_upwards with t
    change 1 - 4 * D t ≤ (upperCountCutoff (1/4) (D t))^2
    by_cases h : D t ≤ 1/4
    · rw [upperCountCutoff_one (by norm_num) h]
      nlinarith [nn t]
    · nlinarith [sq_nonneg (upperCountCutoff (1/4) (D t))]
  have one : IntegrableOn (fun _ : ℝ => (1:ℝ)) I := continuous_const.integrableOn_Icc
  have vol : volume.real I = r := by
    rw [show I = Icc lo (lo+r) from rfl, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [integral_sub one (intD.const_mul 4), integral_const_mul, setIntegral_const, vol] at lower
  change (T.card : ℝ) * _ ≤ _ at cap
  change _ ≤ ∫ t in I, (upperCountCutoff (1/4) (D t))^2
  simp only [smul_eq_mul, mul_one] at lower
  linarith only [cap, mean, lower]

/-- **Average over the radius.** For a function `w` that vanishes at high counts, the average of
the mass of `w` times the strip factor over an interval of radii is at least three quarters of the
mass of `w`. Hence one radius has this property. -/
theorem retained_weighted_radius (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν]
    (V : Set Cell) (mV : MeasurableSet V) (L : Cell → Phys) (mL : Measurable L)
    (z : Phys) {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (lo : ℝ)
    (w : SectorConfig N → ℝ) (mw : Measurable w) (unit : ∀ x, |w x| ≤ 1)
    (cap : ∀ x, w x ≠ 0 → electronCount V x * (ℓ * ∫ t, collarProfile t) ≤ r/16) :
    let H := fun t => ∫ x, (w x * chartCollar V L z r ℓ t x)^2 ∂ν
    let W := ∫ x, (w x)^2 ∂ν
    ∃ t ∈ Icc lo (lo+r), (3/4)*W ≤ H t := by
  intro H W
  let I := Icc lo (lo+r)
  let μ := volume.restrict I
  let : IsFiniteMeasure μ := ⟨by change volume.restrict I univ < ⊤; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have vol : volume.real I = r := by
    rw [show I = Icc lo (lo+r) from rfl, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have nonzero : volume I ≠ 0 := by
    intro h
    have : volume.real I = 0 := by simp [Measure.real, h]
    linarith
  have meas : Measurable (fun q : ℝ × SectorConfig N => chartCollar V L z r ℓ q.1 q.2) := by
    unfold chartCollar
    simp_rw [sum_filter]
    apply (cap_smooth _).continuous.measurable.comp
    apply Finset.measurable_sum
    intro i _
    have pos : Measurable (fun q : ℝ × SectorConfig N => (q.2 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
    exact Measurable.ite (pos mV)
      ((collarWeight_smooth r ℓ).continuous.measurable.comp
        (((mL.comp pos).sub measurable_const).norm.sub measurable_fst)) measurable_const
  have joint : Integrable (fun q : ℝ × SectorConfig N => (w q.2 * chartCollar V L z r ℓ q.1 q.2)^2) (μ.prod ν) := by
    apply (integrable_const (1:ℝ)).mono' (((mw.comp measurable_snd).mul meas).pow_const 2).aestronglyMeasurable
    filter_upwards with q
    change ‖(w q.2 * chartCollar V L z r ℓ q.1 q.2)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_mul]
    have h : |chartCollar V L z r ℓ q.1 q.2| ≤ 1 := by
      unfold chartCollar upperCountCutoff
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (unit _)
  have iw : Integrable (fun x => (w x)^2) ν := by
    apply (integrable_const (1:ℝ)).mono' (mw.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖(w x)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact unit x
  have paid : (3*r/4)*W ≤ ∫ t in I, H t := by
    change _ ≤ ∫ t, ∫ x, (w x * chartCollar V L z r ℓ t x)^2 ∂ν ∂μ
    rw [integral_integral_swap joint]
    change (3*r/4)*(∫ x, (w x)^2 ∂ν) ≤ _
    rw [←integral_const_mul]
    apply integral_mono_ae (iw.const_mul _) joint.swap.integral_prod_left
    filter_upwards with x
    change (3*r/4)*(w x)^2 ≤ ∫ t, (w x * chartCollar V L z r ℓ t x)^2 ∂μ
    by_cases zero : w x = 0
    · simp [zero]
    simp only [mul_pow,integral_const_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right
      (chartCollar_retention V L z lo hr hℓ x (cap x zero)) (sq_nonneg (w x))
  obtain ⟨t, ht, avg⟩ := exists_setAverage_le nonzero measure_Icc_lt_top.ne joint.integral_prod_left
  rw [setAverage_eq, vol, smul_eq_mul] at avg
  refine ⟨t, ht, le_trans ?_ avg⟩
  rw [← div_eq_inv_mul, le_div_iff₀ hr]
  linarith only [paid]

end ThermalCrystals.RadialCountCutoff
