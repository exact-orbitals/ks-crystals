import ThermalCrystals.Ground.GroundLocalBudgetCover
import ThermalCrystals.Ground.GroundTaggedHessian

/-!
# Local budgets on a ground cell: the short pair budget

The short pair budget of a window `U` sums the nonnegative short kernel `positiveShort` over
the electron pairs with at least one member in `U`.


The smear is assumed small against the lattice, as in the field budget: the uniform bound on
the smeared self energy (`short_kernel_uniform_data`) is proved under that assumption.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport LocalBudget ClampedCopies

/-! ### Algebra of the pair observables -/

section Algebra

variable {n : ℕ}

private theorem positiveShort_nonneg (S : Lattice) (η : NeutralSmear) (θ : Cell) :
    0 ≤ positiveShort S η θ :=
  le_max_right _ _

/-- The pair budget is nonnegative. -/
theorem pairBudget_nonneg (S : Lattice) (η : NeutralSmear) (U : Set Cell)
    (q : Fin n → Cell × Fin 2) : 0 ≤ pairBudget S η U q := by
  unfold pairBudget
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact positiveShort_nonneg S η _
  · exact le_rfl

/-- The pair budget of a measurable window is a measurable function of the configuration. -/
theorem measurable_pairBudget (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {U : Set Cell} (hU : MeasurableSet U) :
    Measurable fun q : Fin n → Cell × Fin 2 => pairBudget S η U q := by
  have tag (i : Fin n) : MeasurableSet {q : Fin n → Cell × Fin 2 | (q i).1 ∈ U} :=
    (measurable_fst.comp (measurable_pi_apply i)) hU
  unfold pairBudget
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite ((tag i).union (tag j))
    ((positiveShort_measurable S η hη).comp
      (((measurable_pi_apply i).fst).sub ((measurable_pi_apply j).fst))) measurable_const

private theorem ite_or_le_sum {α ι : Type*} [Fintype ι] (U : ι → Set α) {V : Set α}
    (hV : V ⊆ ⋃ j, U j) (x y : α) {a : ℝ} (ha : 0 ≤ a) {_ : Decidable (x ∈ V ∨ y ∈ V)}
    {_ : ∀ j, Decidable (x ∈ U j ∨ y ∈ U j)} :
    (if x ∈ V ∨ y ∈ V then a else 0) ≤ ∑ j, if x ∈ U j ∨ y ∈ U j then a else 0 := by
  have pos (j : ι) : 0 ≤ if x ∈ U j ∨ y ∈ U j then a else 0 := by
    split_ifs
    · exact ha
    · exact le_rfl
  split_ifs with h
  · have member : ∃ j, x ∈ U j ∨ y ∈ U j := by
      rcases h with h | h
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hV h)
        exact ⟨j, Or.inl hj⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hV h)
        exact ⟨j, Or.inr hj⟩
    obtain ⟨j, hj⟩ := member
    exact (ite_eq_left hj).symm.le.trans
      (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ j))
  · exact Finset.sum_nonneg fun j _ => pos j

/-- The pair budget is subadditive over a finite cover of the window. -/
theorem pairBudget_le_sum (S : Lattice) (η : NeutralSmear) {ι : Type*} [Fintype ι]
    (U : ι → Set Cell) {V : Set Cell} (hV : V ⊆ ⋃ j, U j) (q : Fin n → Cell × Fin 2) :
    pairBudget S η V q ≤ ∑ j, pairBudget S η (U j) q := by
  unfold pairBudget
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  exact ite_or_le_sum U hV (q i).1 (q k).1 (positiveShort_nonneg S η _)

end Algebra

/-! ### Level stability retaining the short pair energy -/

variable {Λ : Lattice}

end ThermalCrystals.Ground
