import ThermalCrystals.Ground.OneHoleJetLiftLocalWordRadial
import ThermalCrystals.Ground.OneHoleJetLiftLocalCubicInputs
import ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorSymbol
import ThermalCrystals.Ground.OneHoleJetLiftLocalPolySeven

/-! # Sixth-order value and IMS inputs on the same coordinate words

The quadratic row uses the full even quadratic and the projected
linear row. The gate m+7 supplies the IMS column directly and the
value column after replacing m by m+1.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge

def OneHoleWordAt {Λ : Lattice} {M : NeutralMotif Λ} (f : OneHoleChartFamily M)
    (k s : ℕ) (φ : Cutoff 3) : Prop :=
  ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
    ∃ u : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)),
      (∀ᵐ x ∂volume, u x = φ x • f l hl E x) ∧ OneHoleModeOrder s (angularTail k u) B

theorem OneHoleWordAt.raise {Λ : Lattice} {M : NeutralMotif Λ} {f : OneHoleChartFamily M}
    {k d s : ℕ} {φ : Cutoff 3} (paid : OneHoleWordAt f k s φ) (le : k ≤ d) :
    OneHoleWordAt f d s φ := by
  obtain ⟨B,L,_,h⟩ := paid
  refine ⟨max 0 (oneHoleTailOrderCost s B),L,le_max_left _ _,?_⟩
  intro l hl hL E
  obtain ⟨u,r,b⟩ := h l hl hL E
  exact ⟨u,r,oneHole_order_mono (oneHole_raise_tail_order le u b) (le_max_right _ _)⟩

end ThermalCrystals.Ground
