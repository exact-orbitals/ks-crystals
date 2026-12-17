import ThermalCrystals.Ground.TwoHoleTailAssemblySecondLimit
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Generic y-limit handback

The pad assembler takes weak convergence for the actual quotient families.
Apply the identified chart limit to every cofinal reindexing to obtain
this premise on the original sequence, without choosing a common
subsequence across conormal words or pads.

The uniform section producer is `yword_pad_assembly`. Its nonempty sets
and bounds pass through `yderivative_pad_assembly` using the weak-family
premise below. Uniform infima across regularizers then give the
unregularized T1 input for the plateau and shell readouts. No kinetic
convergence is used to infer a graph norm or a section bound.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- Weak convergence can be checked by taking a further subsequence of each
cofinal reindexing. Keep this filter argument independent of the chart type. -/
private theorem weakTo_of_cofinal_subseq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {s : ℕ → V} {v : V}
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ψ : ℕ → ℕ, WeakTo (fun m => s (ns (ψ m))) v) :
    WeakTo s v := by
  intro test
  refine Filter.tendsto_of_subseq_tendsto
    (x := fun m => ⟪s m, test⟫_ℂ) (l := atTop) (f := 𝓝 ⟪v, test⟫_ℂ) ?_
  intro ns hns
  obtain ⟨ψ, hw⟩ := h ns hns
  exact ⟨ψ, hw test⟩

namespace TransverseDomain

variable {B Q : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [TopologicalSpace.SeparableSpace B] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]

/-- The plain kinetic difference quotients converge weakly to the chart's
actual y-derivative slot along the original step sequence. -/
theorem chart_yQuot_weakTo_full {E : Q →L[ℂ] Lp B 2 μ} (hinj : Function.Injective E)
    (W : Lp (graph E) 2 μ) (i : Fin 3) (step : ℕ → ℝ) (hstep : ∀ m, step m ≠ 0)
    (hstep₁ : ∀ m, |step m| ≤ 1) (hlim : Tendsto step atTop (𝓝 0)) :
    WeakTo (fun m => (yQuot i (step m)).compLp ((chart E hinj).kinetic.compLp W))
      (((chart E hinj).dy i).compLp W) := by
  let G : AngularChartDomain (graph E) Q (Lp B 2 μ) 3 := chart E hinj
  let u : Lp (Lp B 2 μ) 2 μ := G.kinetic.compLp W
  let d : Lp (Lp B 2 μ) 2 μ := (G.dy i).compLp W
  let s : ℕ → Lp (Lp B 2 μ) 2 μ := fun m => (yQuot i (step m)).compLp u
  change WeakTo s d
  refine weakTo_of_cofinal_subseq (s := s) (v := d) ?_
  intro ns hns
  let step' : ℕ → ℝ := fun m => step (ns m)
  have nz : ∀ m, step' m ≠ 0 := fun m => hstep (ns m)
  have small : ∀ m, |step' m| ≤ 1 := fun m => hstep₁ (ns m)
  have lim : Tendsto step' atTop (𝓝 0) := hlim.comp hns
  have sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeakTo (fun m => s (ns (ψ m))) d :=
    chart_yQuot_weakTo hinj W i step' nz small lim
  obtain ⟨ψ, _, hw⟩ := sub
  exact ⟨ψ, hw⟩

end TransverseDomain

namespace ConormalChartColumns

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {n : ℕ}

end ConormalChartColumns
end ThermalCrystals.Ground.ColumnEngine
