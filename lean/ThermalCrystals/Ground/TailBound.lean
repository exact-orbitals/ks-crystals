module

public import ThermalCrystals.Ground.TailInduction
public import ThermalCrystals.Ground.TemperedClass

/-! # The bounds for an angular tail at all orders

`TailBound m d r B f` collects the bounds of the induction for the orders `j ≤ m` in the first tag
(`TailBound.of_states`). They are bounds in the class `Tempered` (`TailBound.tempered`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {K : H →L[ℝ] H} {f : Euclid 6 → H} {m d : ℕ} {r B : ℝ}

/-- The derivatives of `f` of order `j ≤ m` in the first tag and of order at most two in the second,
with the weight `‖x‖ ^ (j - d - 2)₊`, have norms at most `B` near the two tags. Those without a
weight are derivatives across the axis `x = 0`. -/
def TailBound (m d : ℕ) (r B : ℝ) (f : Euclid 6 → H) : Prop :=
  ∀ a, orderX a ≤ m → orderY a ≤ 2 → ∃ g, HasWeakDerivative (punctured r r) a f g ∧
    SquareBound (punctured r r) B (fun z => ‖tagX z‖ ^ (orderX a - d - 2) • g z) ∧
      (orderX a ≤ d + 2 → HasWeakDerivative (tagBall r r) a f g)

/-- The bounds for all orders follow from the states of the induction. -/
theorem TailBound.of_states
    (state : ∀ J, 1 ≤ J → J ≤ m → ∃ v, TailState K v J d r r B ∧
      ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → f z = maskedTail K d v z)
    (hm : 1 ≤ m) : TailBound m d r B f := by
  have low (a) (J) (hJ : 1 ≤ J) (hJm : J ≤ m) (hJd : J ≤ d + 2) (haJ : orderX a ≤ J)
      (ha : orderY a ≤ 2) : ∃ g, HasWeakDerivative (punctured r r) a f g ∧
      SquareBound (punctured r r) B (fun z => ‖tagX z‖ ^ (orderX a - d - 2) • g z) ∧
        (orderX a ≤ d + 2 → HasWeakDerivative (tagBall r r) a f g) := by
    obtain ⟨v, S, same⟩ := state J hJ hJm
    obtain ⟨g, jet, zero, bound⟩ := S.ball hJd
    have weak := jet.weak a ⟨haJ, ha⟩
    rw [zero] at weak
    have weak' := weak.congr_left same
    refine ⟨g a, weak'.mono inter_subset_left, ?_, fun _ => weak'⟩
    have e : orderX a - d - 2 = 0 := by omega
    simp only [e, pow_zero, one_smul]
    exact (bound a ⟨haJ, ha⟩).mono inter_subset_left le_rfl
  intro a ha ha'
  rcases Nat.eq_zero_or_pos (orderX a) with h0 | hpos
  · exact low a 1 le_rfl hm (by omega) (by omega) ha'
  by_cases hd : orderX a ≤ d + 2
  · exact low a (orderX a) hpos ha hd le_rfl ha'
  · obtain ⟨v, S, same⟩ := state (orderX a) hpos ha
    obtain ⟨g, weak, bound⟩ := S.top a rfl ha'
    exact ⟨g, weak.congr_left (same.mono fun z h hz => h hz.1), bound, fun h => absurd h hd⟩

/-- The bounds at all orders, as one jet off the axis. -/
theorem TailBound.tempered (h : TailBound m d r B f) (hf : LocallyL2 (punctured r r) f) :
    Tempered r r (d + 2) m 2 B f := by
  classical
  have openU := isOpen_punctured r r
  have each (a) (ha : a ∈ tagOrder m 2) : ∃ g, HasWeakDerivative (punctured r r) a f g ∧
      SquareBound (punctured r r) B fun z => ‖tagX z‖ ^ (orderX a - d - 2) • g z := by
    obtain ⟨g, weak, bound, -⟩ := h a ha.1 ha.2
    exact ⟨g, weak, bound⟩
  choose! g weak bound using each
  have loc (a) (ha : a ∈ tagOrder m 2) : LocallyL2 (punctured r r) (g a) := by
    have := bound a ha
    simp only [← zpow_natCast] at this
    exact this.locallyL2_of_weight
  have start (a) : a = 0 → a ∈ tagOrder m 2 → ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      z ∈ punctured r r → f z = g a z := by
    rintro rfl ha
    exact (HasWeakDerivative.refl f).unique openU hf (loc 0 ha) (weak 0 ha)
  refine ⟨fun a => if a = 0 then f else g a, ⟨isLowerSet_tagOrder m 2, fun a ha => ?_, fun a ha =>
    ?_⟩, ite_eq_left rfl, fun a ha => ?_⟩
  · by_cases h0 : a = 0
    · simpa only [h0, ↓reduceIte] using hf
    · simpa only [h0, ↓reduceIte] using loc a ha
  · by_cases h0 : a = 0
    · simpa only [h0, ↓reduceIte] using HasWeakDerivative.refl f
    · simpa only [h0, ↓reduceIte] using weak a ha
  · have := bound a ha
    rw [Nat.sub_sub] at this
    by_cases h0 : a = 0
    · simp only [h0, ↓reduceIte]
      rw [h0] at this ha
      refine this.congr ?_
      filter_upwards [ae_restrict_of_ae (start 0 rfl ha), ae_restrict_mem openU.measurableSet]
        with z e hz
      rw [e hz]
    · simpa only [h0, ↓reduceIte] using this

end ThermalCrystals.Ground.LiftRegularity
