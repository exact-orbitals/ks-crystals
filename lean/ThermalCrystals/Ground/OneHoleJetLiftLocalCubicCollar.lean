import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordPoles
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordCut
import ThermalCrystals.Ground.OneHoleJetLiftLocalQuadCollar

/-! # Uniform cutoff losses in the quadratic and cubic equations

Use two distinguished coordinates and an arbitrary inner cutoff θ.
For the cubic row θ itself includes the third coordinate. Both
derivatives of θ remain actual smooth cutoffs on the original ball.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private axis_support from ThermalCrystals.Ground.OneHoleJetLiftLocalQuadCollar

variable {Λ : Lattice} {M : NeutralMotif Λ}

abbrev OneHoleChartFamily {Λ : Lattice} (M : NeutralMotif Λ) :=
  ∀ (l : ℕ) (hl : 1 ≤ l), GroundCell M l hl →
    Phys → ColumnSpace (Λ.supercell l hl) (spectators M l)

def OneHoleChartOrder (f : OneHoleChartFamily M) (s : ℕ) (χ : Cutoff 3) : Prop :=
  ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
    ∃ u : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)),
      OneHoleModeOrder s u B ∧ ∀ᵐ x ∂volume, u x = χ x • f l hl E x

namespace OneHoleChartOrder
variable {f : OneHoleChartFamily M} {s : ℕ} {χ ψ φ : Cutoff 3}

theorem multiplyCut (h : OneHoleChartOrder f s χ) (τ : Cutoff 3) (eq : ∀ x, φ x = τ x * χ x) :
    OneHoleChartOrder f s φ := by
  obtain ⟨B,L,hB,paid⟩ := h
  obtain ⟨D,hD,cap⟩ := oneHole_local_cap s τ
  refine ⟨2^s*(D*B),L,by positivity,?_⟩
  intro l hl hL E
  obtain ⟨v,b,e⟩ := paid l hl hL E
  refine ⟨_,oneHole_local_order_cut cap b,?_⟩
  filter_upwards [cutColumn_ae τ v,e] with x a r
  rw [a,r,eq]
  exact smul_smul _ _ _

end OneHoleChartOrder
end ThermalCrystals.Ground
