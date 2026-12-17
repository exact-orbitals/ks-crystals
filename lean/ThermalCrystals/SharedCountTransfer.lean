import ThermalCrystals.SharedCountPhysicalRadius
import ThermalCrystals.SharedCountPostselection

/-!
# The upper count transition from one abstract transfer inequality

The radial replacement comparison is stated once, for an arbitrary probability
law of tagged spin configurations on a supertorus. Its single input is the
*transfer inequality* at each collar radius of the window: the net gain of a
number- and spin-preserving replacement of the gated state, which is
quadratic in the crowd threshold `K`, is at most a postselection entropy
term `τ · negMulLog p` plus half of the localization cost of the gate.

* Positive temperature: `τ = 1/β`. The Gibbs instance, through the canonical
  variational principle, is in `SharedCountReplacement`.
* Zero temperature: `τ = 0`, the form produced by ground minimality. Since
  `negMulLog p ≥ 0` on `[0,1]`, it implies the case `τ = 1`.

Everything else is proved here for an arbitrary law: retention of the capped
crowd event, the radius selection, the gate localization budget (with its
only absolute error on the outer crowd event), the exponentially small mass
below half the threshold, and absorption of the entropy and lower-order
costs. The window, the gate and its derivatives are the physical ones of
`SharedCountPhysicalGate`; the generic statements below repeat the Gibbs
statements `physical_radius_retention`, `physical_kinetic_budget` and
`physical_gate_low_count_mass` with the configuration law as a parameter.
-/

noncomputable section
open MeasureTheory Set Metric Finset
open scoped Classical

namespace ThermalCrystals.RadialCountGate
open PhysicalBoundary

variable {N : ℕ}

/-- Generic form of `physical_radius_retention`: retention of the capped
crowd event and a collar radius attaining three quarters of the weight. -/
theorem law_radius_retention (S : Lattice) (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν]
    (z : Phys) {r a lo : ℝ} (hr : 0 < r) (ha : 0 < a) (low : 2*r < lo) (pad : lo+3*r ≤ a)
    (fit : 2*a < greenInjectivityRadius S) (K α b : ℝ) (hK : 0 ≤ K) (hb : 0 < b) :
    let χ := physicalCountProfile S z hr
    let ξ := physicalCountProfile S z ha
    let ℓ := r/(32*(1+b)*(1+∫ t, collarProfile t))
    let w := fun x : SectorConfig N => lowerCountGate K α (profileCount χ.val x) *
      upperCountGate b (profileCount ξ.val x)
    let E := {x : SectorConfig N | K ≤ taggedCount (radialCoreBall S z r) x ∧
      taggedCount (radialCoreBall S z (2*a)) x ≤ b}
    ν.real E ≤ ∫ x, (w x)^2 ∂ν ∧
    ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, (3/4)*(∫ x, (w x)^2 ∂ν) ≤
      ∫ x, (gate K α b χ ξ (physicalCollarProfile S z ℓ hr ht) x)^2 ∂ν := by
  intro χ ξ ℓ w E
  obtain ⟨_, L, mL, left, _⟩ := BlobBudget.windowGate_lift S z (by linarith : 0 ≤ 2*a) fit
  let V := radialCoreBall S z a
  have mV := measurableSet_radialCoreBall S z a
  have lower := physical_ball_count (N := N) S z L left hr (by linarith : 2*r ≤ 2*a)
  have outer := physical_ball_count (N := N) S z L left ha le_rfl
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
  have eqn (t : ℝ) (ht : t ∈ I) (x : SectorConfig N) :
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
  refine ⟨?_, t, ht, good, selected⟩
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

/-- Generic form of `physical_kinetic_budget`, for any configuration law. -/
theorem law_kinetic_budget :
    ∃ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N))
      [IsProbabilityMeasure ν] (z : Phys) {r a t ℓ : ℝ}
      (hr : 0 < r) (ha : 0 < a) (ht : 2*r < t) (_hℓ : 0 < ℓ),
      ℓ ≤ r → 2*r ≤ a → t+2*r ≤ 2*a → 2*a < greenInjectivityRadius S →
      ∀ (K α b : ℝ), 0 ≤ K → 0 < b →
      let χ := physicalCountProfile S z hr
      let ξ := physicalCountProfile S z ha
      let ρ := physicalCollarProfile S z ℓ hr ht
      let J := derivatives (N := N) K α b χ ξ ρ
      let w := fun x : SectorConfig N =>
        lowerCountGate K α (profileCount χ.val x) * upperCountGate b (profileCount ξ.val x)
      let H := {x : SectorConfig N | b ≤ taggedCount (radialCoreBall S z (2*a)) x}
      (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
        3 * (((K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2)) * (∫ x, (w x)^2 ∂ν) +
          (A*(D/r^2)/b)*ν.real H) := by
  obtain ⟨A, hA, D, hD, bound⟩ := physical_gate_gradient_cost
  refine ⟨A, hA, D, hD, ?_⟩
  intro S N ν _ z r a t ℓ hr ha ht hℓ lr ra pad fit K α b hK hb χ ξ ρ J w H
  let C := (K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2)
  let E := A*(D/r^2)/b
  have contW : Continuous w := ((lowerCountGate_smooth K α).continuous.comp
    (profileCount χ.val).continuous).mul ((cap_smooth b).continuous.comp (profileCount ξ.val).continuous)
  have measH : MeasurableSet H := measurableSet_le measurable_const
    (measurable_taggedCount (measurableSet_radialCoreBall S z (2*a)))
  have iW := (contW.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  apply RadialCountGate.integrated_gradient_budget ν (fun i j x => J.d i j x) w H C E measH iW
    (fun i j => ((J.d i j).continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  apply (bound S z hr ha ht hℓ lr ra pad fit K α b hK hb x).trans_eq
  by_cases mem : x ∈ H
  · have hh : taggedCount (radialCoreBall S z (2*a)) x ∈ Ici b := mem
    simp only [indicator_of_mem mem, indicator_of_mem hh]
    rfl
  · have hh : taggedCount (radialCoreBall S z (2*a)) x ∉ Ici b := mem
    simp only [indicator_of_notMem mem, indicator_of_notMem hh]
    rfl

/-- Generic form of `physical_gate_low_count_mass`. -/
theorem law_gate_low_count_mass (S : Lattice) (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν]
    (z : Phys) {r : ℝ} (hr : 0 < r)
    (fit : 2*r < greenInjectivityRadius S) (K α b : ℝ) (hK : 4 ≤ K)
    (ξ ρ : WardPilot.Profile S) :
    let χ := physicalCountProfile S z hr
    let E := {x : SectorConfig N | taggedCount (radialCoreBall S z (2*r)) x ≤ K / 2}
    (∫ x in E, (gate K α b χ ξ ρ x)^2 ∂ν) ≤ Real.exp (-(1/2 : ℝ) * K^(1+α)) := by
  intro χ E
  obtain ⟨_, lift, _, left, _⟩ := BlobBudget.windowGate_lift S z (by linarith : 0 ≤ 2*r) fit
  let A := Real.exp (-(1/2 : ℝ) * K^(1+α))
  have pos : 0 ≤ A := (Real.exp_pos _).le
  have mE : MeasurableSet E := measurableSet_le
    (measurable_taggedCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  have cap (v d : ℝ) : (upperCountGate d v)^2 ≤ 1 := by
    unfold upperCountGate
    exact (sq_le_one_iff₀ (Real.smoothTransition.nonneg _)).mpr (Real.smoothTransition.le_one _)
  calc
    _ ≤ ∫ _ in E, A ∂ν := by
      apply setIntegral_mono_on ((gate K α b χ ξ ρ).continuous.pow 2 |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.integrableOn) (integrable_const A).integrableOn mE
      intro x hx
      have low := lowerCountGate_low_mass (α := α) hK
        ((physical_ball_count S z lift left hr le_rfl x).2.trans hx)
      change (lowerCountGate K α _ * upperCountGate b _ * upperCountGate (1/4) _)^2 ≤ A
      rw [mul_pow, mul_pow]
      exact ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (cap _ _)).trans
        (mul_le_of_le_one_right (sq_nonneg _) (cap _ _))).trans low
    _ ≤ ∫ _, A ∂ν := setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ => pos)
    _ = _ := by simp [A]

end ThermalCrystals.RadialCountGate
