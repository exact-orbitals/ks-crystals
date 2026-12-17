import ThermalCrystals.Ground.GenericConormalTransverseForm

/-! # The derivative order and frozen part of each true commutator -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnEngine

/-- Every form in the source carries at least one derivative. The derivative order
on the coefficient plus the order on the physical column is at most the original
ordered word length. -/
theorem conormalWordSources_order (w : List ConormalGenerator) :
    ∀ s∈conormalWordSources w, ∀ v, s.kind=.coefficient v → 0<v.length ∧ v.length+s.column.length≤w.length := by
  induction w with
  | nil => simp [conormalWordSources]
  | cons g w ih =>
    intro s hs v hv
    simp only [conormalWordSources,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with ⟨p,hp,hs⟩ | (rfl|rfl|rfl)
    · obtain ⟨c,k,col⟩ := p
      cases k with
      | tag => simp only [ConormalWordSource.differentiate,List.mem_cons,List.not_mem_nil,or_false] at hs
               rcases hs with (rfl|rfl|rfl) <;> contradiction
      | pole => simp only [ConormalWordSource.differentiate,List.mem_cons,List.not_mem_nil,or_false] at hs
                rcases hs with (rfl|rfl) <;> contradiction
      | coefficient u =>
        have old := ih _ hp u rfl
        simp only [ConormalWordSource.differentiate,List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl|rfl <;> cases hv <;> simp_all [List.length_cons] <;> omega
    · contradiction
    · contradiction
    · cases hv;simp [Nat.add_comm]

/-- The x-independent transverse kinetic, drift and shift drop out of every true
coefficient commutator, even for the totalized Fréchet derivative at singular
points. -/
theorem conormalScalarWord_nonempty_add_const (g : ConormalGenerator) (w : List ConormalGenerator)
    (f : Phys → ℂ) (c : ℂ) : conormalScalarWord (g::w) (fun y => f y+c)=conormalScalarWord (g::w) f := by
  induction w generalizing g with
  | nil => funext x;simp only [conormalScalarWord,fderiv_add_const]
  | cons h t ih => change (fun x => fderiv ℝ (conormalScalarWord (h::t) _) x _) = _
                   rw [ih];rfl

namespace ConormalChartColumns
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "W" => ProductChartGraph 3 Q H

end ConormalChartColumns
end ThermalCrystals.Ground.ColumnEngine
