import ThermalCrystals.Ground.GenericConormalInduction
import Mathlib.Data.Set.Finite.List

/-!
# The pad induction in max form

A per-pad step in max form: if every input of the step at `(p, j)` (the base cap `M` and the
energies of lower ranks at pads `j' ≤ j + d`) is at most `Y`, then `e p j ≤ K (1 + Y)`. Strong
induction on the rank gives an explicit bound `padBound K M r` at rank `r`
(`max_pad_induction_ok`). The factor counting the inputs of a step is absorbed in `K`, so no
finite source list has to be fixed.

`ConormalGenerator` is finite, so the words of bounded length form a finite set
(`finite_words`); constants chosen per word are uniform over it.
-/

noncomputable section

namespace ThermalCrystals.Ground.ColumnEngine

/-- The bound at rank `r`, monotone in `r`. -/
def padBound (K M : ℝ) : ℕ → ℝ
  | 0 => K * (1 + M)
  | r + 1 => max (padBound K M r) (K * (1 + max M (padBound K M r)))

theorem padBound_mono (K M : ℝ) : Monotone (padBound K M) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- **The pad induction in max form, with qualitative existence.** A predicate `ok` (for example
that a section set is nonempty) is carried along: the step proves `ok` and the bound at `(p, j)`
from `ok` and the bound `Y` at every cited index. -/
theorem max_pad_induction_ok {ι : Type*} (e : ι → ConormalIndex → ℕ → ℝ) (ok : ι → ConormalIndex → ℕ → Prop)
    (j₀ m₀ N d : ℕ) {K M : ℝ}
    (step : ∀ z p j, p.admissible j₀ m₀ → j + d * p.rank m₀ ≤ d * (N + 1) →
      ∀ Y : ℝ, M ≤ Y →
      (∀ z' q j', q.admissible j₀ m₀ → q.rank m₀ < p.rank m₀ → j' ≤ j + d → ok z' q j' ∧ e z' q j' ≤ Y) →
      ok z p j ∧ e z p j ≤ K * (1 + Y)) :
    ∀ z p j, p.admissible j₀ m₀ → j + d * p.rank m₀ ≤ d * (N + 1) →
      ok z p j ∧ e z p j ≤ padBound K M (p.rank m₀) := by
  suffices h : ∀ r, ∀ z p j, p.rank m₀ = r → p.admissible j₀ m₀ → j + d * p.rank m₀ ≤ d * (N + 1) →
      ok z p j ∧ e z p j ≤ padBound K M r from fun z p j hp hj => h _ z p j rfl hp hj
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro z p j hr hp hj
    cases r with
    | zero =>
      have := step z p j hp hj M le_rfl (fun z' q j' _ hq _ => by omega)
      simpa [padBound] using this
    | succ r =>
      have cite : ∀ z' q j', q.admissible j₀ m₀ → q.rank m₀ < p.rank m₀ → j' ≤ j + d →
          ok z' q j' ∧ e z' q j' ≤ max M (padBound K M r) := by
        intro z' q j' hq hlt hj'
        have hj'' : j' + d * q.rank m₀ ≤ d * (N + 1) := by
          have : d * q.rank m₀ + d ≤ d * p.rank m₀ := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
          omega
        obtain ⟨h1, h2⟩ := ih (q.rank m₀) (by omega) z' q j' rfl hq hj''
        exact ⟨h1, h2.trans ((padBound_mono K M (by omega : q.rank m₀ ≤ r)).trans (le_max_right _ _))⟩
      obtain ⟨h1, h2⟩ := step z p j hp hj _ (le_max_left _ _) cite
      exact ⟨h1, h2.trans (le_max_right _ _)⟩

/-- The conormal generators are finite. -/
instance : Finite ConormalGenerator :=
  Finite.of_injective (fun v : ConormalGenerator => match v with
    | .dilation => (none : Option (Fin 3))
    | .rotation j => some j)
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- The words of bounded length form a finite set. -/
theorem finite_words (j₀ : ℕ) : {w : List ConormalGenerator | w.length ≤ j₀}.Finite :=
  List.finite_length_le ConormalGenerator j₀

/-- A function on words is bounded on the words of bounded length. -/
theorem exists_bound_words (j₀ : ℕ) (f : List ConormalGenerator → ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ w : List ConormalGenerator, w.length ≤ j₀ → f w ≤ K := by
  obtain ⟨K, hK⟩ := ((finite_words j₀).image f).bddAbove
  exact ⟨max K 0, le_max_right _ _, fun w hw => (hK ⟨w, hw, rfl⟩).trans (le_max_left _ _)⟩

end ThermalCrystals.Ground.ColumnEngine
