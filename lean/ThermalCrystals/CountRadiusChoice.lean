module

public import ThermalCrystals.CountCutoffOnBall
public import ThermalCrystals.CountRadiusAverage

/-! # Choice of the radius of the ball -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset
open scoped Classical
namespace ThermalCrystals.RadialCountCutoff
open Interacting

/-- The width `ℓ = r / (32 (1+b) (1+P))` of the strip is so small that for a count of at most `2b`
the mean number of electrons in the strip is at most `1/16`. -/
theorem collar_width_bounds {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    let P := ∫ t, collarProfile t
    let ℓ := r/(32*(1+b)*(1+P))
    0 < ℓ ∧ ℓ ≤ r ∧ (2*b)*(ℓ*P) ≤ r/16 := by
  intro P ℓ
  have nn : 0 ≤ P := integral_nonneg fun t => (collarProfile_range t).1.le
  have pos : 0 < 1+b := by linarith
  have posP : 0 < 1+P := by linarith
  have denom : 1 ≤ 32*(1+b)*(1+P) := by
    apply one_le_mul_of_one_le_of_one_le _ (by linarith)
    apply one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith)
  have lh : 0 < ℓ := div_pos hr (zero_lt_one.trans_le denom)
  refine ⟨lh, div_le_self hr.le denom, ?_⟩
  calc
    _ ≤ (2*(1+b))*(ℓ*(1+P)) := by gcongr <;> linarith
    _ = r/16 := by dsimp [ℓ]; field_simp; ring

/-- **Choice of the radius.** Averaged over the radii in an interval of length `r`, the cutoff
keeps three quarters of the mass of the product of the lower and upper factors. Hence some radius
does, and this mass is at least the probability of a high count in the inner ball and a low count
in the outer ball. -/
theorem radius_retention (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν]
    (z : Phys) {r a lo : ℝ} (hr : 0 < r) (ha : 0 < a) (low : 2*r < lo) (pad : lo+3*r ≤ a)
    (fit : 2*a < greenInjectivityRadius S) (K α b : ℝ) (hK : 0 ≤ K) (hb : 0 < b) :
    let χ := countProfile_cartesian S z hr
    let ξ := countProfile_cartesian S z ha
    let ℓ := r/(32*(1+b)*(1+∫ t, collarProfile t))
    let w := fun x : SectorConfig N => lowerCountCutoff K α (profileCount χ.val x) *
      upperCountCutoff b (profileCount ξ.val x)
    let E := {x : SectorConfig N | K ≤ electronCount (torusBall S z r) x ∧
      electronCount (torusBall S z (2*a)) x ≤ b}
    ν.real E ≤ ∫ x, (w x)^2 ∂ν ∧
    ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, (3/4)*(∫ x, (w x)^2 ∂ν) ≤
      ∫ x, (cutoff K α b χ ξ (collarProfile_cartesian S z ℓ hr ht) x)^2 ∂ν := by
  intro χ ξ ℓ w E
  obtain ⟨_, L, mL, left, _⟩ := Crowding.windowCutoff_lift S z (by linarith : 0 ≤ 2*a) fit
  let V := torusBall S z a
  have mV := measurableSet_radialCoreBall S z a
  have lower := exists_ball_count (N := N) S z L left hr (by linarith : 2*r ≤ 2*a)
  have outer := exists_ball_count (N := N) S z L left ha le_rfl
  have cont : Continuous w := ((lowerCountCutoff_smooth K α).continuous.comp
    (profileCount χ.val).continuous).mul ((cap_smooth b).continuous.comp (profileCount ξ.val).continuous)
  have unit (x) : |w x| ≤ 1 := by
    change |lowerCountCutoff K α _ * upperCountCutoff b _| ≤ 1
    have lo := lowerCountCutoff_bounds (α := α) hK (profileCount χ.val x)
    unfold upperCountCutoff
    rw [abs_mul, abs_of_nonneg lo.1.le, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right lo.1.le (Real.smoothTransition.le_one _)).trans lo.2
  have width := collar_width_bounds hr hb
  have data (x) (hx : w x ≠ 0) : electronCount V x * (ℓ * ∫ t, collarProfile t) ≤ r/16 := by
    have below : profileCount ξ.val x ≤ 2*b := by
      by_contra! bad
      exact hx (by simp [w, upperCountCutoff_zero hb bad.le])
    exact (mul_le_mul_of_nonneg_right ((outer x).1.trans below) (mul_nonneg width.1.le
      (integral_nonneg fun t => (collarProfile_range t).1.le))).trans width.2.2
  let I := Icc lo (lo+r)
  have eqn (t : ℝ) (ht : t ∈ I) (x : SectorConfig N) :
      upperCountCutoff (1/4) (∑ i, periodizedSmear S (radialCollar z t r ℓ) (x i).1) =
        chartCollar V L z r ℓ t x := by
    unfold chartCollar
    congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    have room : t+2*r ≤ a := by linarith [ht.2]
    rw [chart_periodized S L (D := closedBall z a)
      (fun q hq => left q (closedBall_subset_closedBall (by linarith) hq))
      ((radialCollar_support z hr).trans (closedBall_subset_closedBall room))]
    rfl
  obtain ⟨t, ht, sel⟩ :=
    retained_weighted_radius ν V mV L mL z hr width.1 lo w cont.measurable unit data
  have good : 2*r<t := low.trans_le ht.1
  have selected : (3/4)*(∫ x, (w x)^2 ∂ν) ≤
      ∫ x, (cutoff K α b χ ξ (collarProfile_cartesian S z ℓ hr good) x)^2 ∂ν := by
    apply sel.trans_eq
    apply integral_congr_ae
    filter_upwards with x
    change (w x * chartCollar V L z r ℓ t x)^2 =
      (w x * upperCountCutoff (1/4) (profileCount (collarProfile_cartesian S z ℓ hr good).val x))^2
    rw [profileCount_value, ← eqn t ht]
    rfl
  refine ⟨?_, t, ht, good, selected⟩
  have mE : MeasurableSet E := (measurableSet_le measurable_const
    (measurable_electronCount (measurableSet_radialCoreBall S z r))).inter
      (measurableSet_le (measurable_electronCount (measurableSet_radialCoreBall S z (2*a))) measurable_const)
  calc
    _ = ∫ x, E.indicator (fun _ => (1:ℝ)) x ∂ν := by
      rw [integral_indicator mE, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator mE)
        ((cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x
      by_cases h : x ∈ E
      · rw [indicator_of_mem h]
        change 1 ≤ (lowerCountCutoff K α (profileCount χ.val x) *
          upperCountCutoff b (profileCount ξ.val x))^2
        have loEq : lowerCountCutoff K α (profileCount χ.val x) = 1 :=
          lowerCountCutoff_at_threshold (h.1.trans (lower x).1)
        have hiEq : upperCountCutoff b (profileCount ξ.val x) = 1 :=
          upperCountCutoff_one hb ((outer x).2.trans h.2)
        rw [loEq, hiEq]
        norm_num
      · rw [indicator_of_notMem h]
        exact sq_nonneg _

end ThermalCrystals.RadialCountCutoff
