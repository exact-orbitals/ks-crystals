import ThermalCrystals.Ground.TwoHoleTailYQuotientLimit
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartNorming

/-! The two projections of a single unmasked graph sequence and its first-y limit. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ}

/-- Take the plain kinetic subsequence first, then restrict the same
graph sequence. The kinetic limit identifies the new root uniquely.
The plain subsequence is the output of TransverseDomain.chart_yQuot_weakTo. -/
theorem physical_root_graph_limit [TopologicalSpace.SeparableSpace F]
    (E : F →L[ℂ] H) (q : ℕ → Lp F 2 μ) {B : ℝ} (bound : ∀ m, ‖q m‖ ^ 2 ≤ B)
    (plain : ℕ → Lp H 2 μ) (eq : ∀ m, E.compLp (q m) = plain m) (d : Lp H 2 μ)
    (weak : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeakTo (plain ∘ ψ) d) :
    ∃ v : Lp F 2 μ, E.compLp v = d ∧ ‖v‖ ≤ Real.sqrt B ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakTo (q ∘ φ) v := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  letI : SecondCountableTopology (Lp F 2 μ) := Lp.SecondCountableTopology
  obtain ⟨ψ, hψ, hw⟩ := weak
  obtain ⟨v, hv, θ, hθ, lim⟩ := exists_weakTo_subseq (q ∘ ψ) (Real.sqrt B)
    (fun m => Real.le_sqrt_of_sq_le (bound (ψ m)))
  refine ⟨v, ?_, hv, ψ ∘ θ, hψ.comp hθ, lim⟩
  have proj : WeakTo (fun m => E.compLp (q (ψ (θ m)))) (E.compLp v) :=
    lim.map (E.compLpL 2 μ)
  have same : (fun m => E.compLp (q (ψ (θ m)))) = (plain ∘ ψ) ∘ θ :=
    funext fun m => eq (ψ (θ m))
  rw [same] at proj
  exact proj.unique (hw.comp hθ)

end ThermalCrystals.Ground.ColumnEngine
