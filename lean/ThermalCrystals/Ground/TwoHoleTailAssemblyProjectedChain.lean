import ThermalCrystals.Ground.TwoHoleConormalSlice
import ThermalCrystals.Ground.TwoHoleLiftStatements

/-!
# Slice the projected x-word rows for the plateau readout

The already identified kinetic slots may have no target in a full graph.
The row and its joint representative are therefore inputs. This lemma
adds the sliced word chain and leaves the representatives unchanged.
-/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

/-- Read the frozen x-word chain from the projected kinetic rows.
All the row identities must hold on the punctured chart for the same
kinetic columns as the joint representatives. -/
theorem projected_rows_word_chain {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (r s : ℝ) (j₀ : ℕ)
    (c : List ConormalGenerator → List (Fin 3) → Lp (Lp K 2 μ) 2 μ)
    (u : List ConormalGenerator → List (Fin 3) → Phys × Phys → K)
    (hMem : ∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 → MemLp (u σ w) 2 ν)
    (hRead : ∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
      ∀ᵐ x ∂μ, (fun y => c σ w x y) =ᵐ[μ] fun y => u σ w (x, y))
    (hRow : ∀ (σ : List ConormalGenerator) (V : ConormalGenerator) (w : List (Fin 3)),
      σ.length < j₀ → w.length ≤ 2 →
      V.WeakDerivativeOn (ball (0 : Phys) r \ {0}) (c σ w) (c (V :: σ) w)) :
    ∀ w : List (Fin 3), w.length ≤ 2 → HasConormalWordChain r s (fun σ => u σ w) j₀ := by
  intro w hw σ V hσ
  have hσ' : (V :: σ).length ≤ j₀ := by
    simpa only [List.length_cons] using Nat.succ_le_of_lt hσ
  have row := conormalSlice_slice_weakDeriv_holds K V (ball (0 : Phys) r \ {0})
    (isOpen_ball.sdiff isClosed_singleton) (c σ w) (c (V :: σ) w)
    (u σ w) (u (V :: σ) w) (hMem σ w hσ.le hw) (hMem (V :: σ) w hσ' hw)
    (hRead σ w hσ.le hw) (hRead (V :: σ) w hσ' hw) (hRow σ V w hσ hw)
  exact ae_restrict_of_ae row

end ThermalCrystals.Ground.ColumnEngine
