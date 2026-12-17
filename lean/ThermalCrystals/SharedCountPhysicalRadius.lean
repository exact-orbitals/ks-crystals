import ThermalCrystals.SharedCountPhysicalGate
import ThermalCrystals.SharedCountRadius

/-! # Averaged radial-gate mass in the original physical sector -/
noncomputable section
open MeasureTheory Set Metric Finset
open scoped Classical
namespace ThermalCrystals.RadialCountGate
open PhysicalBoundary

/-- A width of order `r/(1+b)` pays the whole outer transition, which may
contain nearly twice the plateau budget `b`. -/
theorem physical_collar_width {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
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

/-- With the new positive lower gate, the mean accepted mass pays the entire
squared lower and cap weight, and in particular the original high-core,
capped-outer Gibbs event. A common radius realizes the weighted fraction.
The averaged gate and selected gate are both periodizations of the same
physical collar, including when its chart crosses a seam. -/
theorem physical_radius_retention {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys)
    {r a lo : ℝ} (hr : 0 < r) (ha : 0 < a) (low : 2*r < lo) (pad : lo+3*r ≤ a)
    (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl)) (K α b : ℝ) (hK : 0 ≤ K) (hb : 0 < b) :
    let S := Λ.supercell l hl
    let χ := physicalCountProfile S z hr
    let ξ := physicalCountProfile S z ha
    let ℓ := r/(32*(1+b)*(1+∫ t, collarProfile t))
    let ν := state.configurationLaw
    let w := fun x : SectorConfig (M.q*l^3) => lowerCountGate K α (profileCount χ.val x) *
      upperCountGate b (profileCount ξ.val x)
    let mass := fun t => ∫ x, (w x * upperCountGate (1/4)
      (∑ i, periodizedSmear S (radialCollar z t r ℓ) (x i).1))^2 ∂ν
    let E := {x : SectorConfig (M.q*l^3) | K ≤ taggedCount (radialCoreBall S z r) x ∧
      taggedCount (radialCoreBall S z (2*a)) x ≤ b}
    ν.real E ≤ ∫ x, (w x)^2 ∂ν ∧
    (3*r/4)*(∫ x, (w x)^2 ∂ν) ≤ ∫ t in Icc lo (lo+r), mass t ∧
    ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, (3/4)*(∫ x, (w x)^2 ∂ν) ≤
      ∫ x, (gate K α b χ ξ (physicalCollarProfile S z ℓ hr ht) x)^2 ∂ν := by
  intro S χ ξ ℓ ν w mass E
  obtain ⟨_, L, mL, left, _⟩ := BlobBudget.windowGate_lift S z (by linarith : 0 ≤ 2*a) fit
  let V := radialCoreBall S z a
  have mV := measurableSet_radialCoreBall S z a
  have lower := physical_ball_count (N := M.q*l^3) S z L left hr (by linarith : 2*r ≤ 2*a)
  have outer := physical_ball_count (N := M.q*l^3) S z L left ha le_rfl
  have cont : Continuous w := ((lowerCountGate_smooth K α).continuous.comp
    (profileCount χ.val).continuous).mul ((cap_smooth b).continuous.comp (profileCount ξ.val).continuous)
  have unit (x) : |w x| ≤ 1 := by
    change |lowerCountGate K α _ * upperCountGate b _| ≤ 1
    have lo := lowerCountGate_bounds (α := α) hK (profileCount χ.val x)
    unfold upperCountGate
    rw [abs_mul, abs_of_nonneg lo.1.le, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right lo.1.le (Real.smoothTransition.le_one _)).trans lo.2
  have width := physical_collar_width hr hb
  have data (x) (hx : w x ≠ 0) : taggedCount V x * (ℓ * ∫ t, collarProfile t) ≤ r/16 := by
    have below : profileCount ξ.val x ≤ 2*b := by
      by_contra! bad
      exact hx (by simp [w, upperCountGate_zero hb bad.le])
    exact (mul_le_mul_of_nonneg_right ((outer x).1.trans below) (mul_nonneg width.1.le
      (integral_nonneg fun t => (collarProfile_range t).1.le))).trans width.2.2
  have cmp := retained_weighted_radius ν V mV L mL z hr width.1 lo w cont.measurable unit data
  let I := Icc lo (lo+r)
  have eqn (t : ℝ) (ht : t ∈ I) (x : SectorConfig (M.q*l^3)) :
      upperCountGate (1/4) (∑ i, periodizedSmear S (radialCollar z t r ℓ) (x i).1) =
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
  have avg : (3*r/4)*(∫ x, (w x)^2 ∂ν) ≤ ∫ t in I, mass t := by
    apply cmp.1.trans_eq
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    unfold mass
    simp_rw [eqn t ht]
    rfl
  obtain ⟨t, ht, sel⟩ := cmp.2
  have good : 2*r<t := low.trans_le ht.1
  have selected : (3/4)*(∫ x, (w x)^2 ∂ν) ≤
      ∫ x, (gate K α b χ ξ (physicalCollarProfile S z ℓ hr good) x)^2 ∂ν := by
    apply sel.trans_eq
    apply integral_congr_ae
    filter_upwards with x
    change (w x * chartCollar V L z r ℓ t x)^2 =
      (w x * upperCountGate (1/4) (profileCount (physicalCollarProfile S z ℓ hr good).val x))^2
    rw [profileCount_value, ← eqn t ht]
    rfl
  refine ⟨?_, avg, t, ht, good, selected⟩
  have mE : MeasurableSet E := (measurableSet_le measurable_const
    (measurable_taggedCount (measurableSet_radialCoreBall S z r))).inter
      (measurableSet_le (measurable_taggedCount (measurableSet_radialCoreBall S z (2*a))) measurable_const)
  calc
    _ = ∫ x, E.indicator (fun _ => (1:ℝ)) x ∂ν := by
      rw [integral_indicator mE, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator mE)
        ((cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x
      by_cases h : x ∈ E
      · rw [indicator_of_mem h]
        change 1 ≤ (lowerCountGate K α (profileCount χ.val x) *
          upperCountGate b (profileCount ξ.val x))^2
        have loEq : lowerCountGate K α (profileCount χ.val x) = 1 :=
          lowerCountGate_at_threshold (h.1.trans (lower x).1)
        have hiEq : upperCountGate b (profileCount ξ.val x) = 1 :=
          upperCountGate_one hb ((outer x).2.trans h.2)
        rw [loEq, hiEq]
        norm_num
      · rw [indicator_of_notMem h]
        exact sq_nonneg _

end ThermalCrystals.RadialCountGate
