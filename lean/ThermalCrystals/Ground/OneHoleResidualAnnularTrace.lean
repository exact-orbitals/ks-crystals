module

public import ThermalCrystals.Ground.OneHoleResidualLocalGradient
public import ThermalCrystals.Ground.OneHoleTraceMoments

/-! The first-order part of the trace mask commutator is controlled by the wider trace’s local
kinetic energy, and the diagonal part by its second count moment. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.AnnularResidual

open Interacting Spectator SmoothMultiplier Transport

/-- The first derivative part of the mask commutator on one ensemble and spin slice. -/
def gradientSlice {L : Lattice} {m : ℕ} (z : Cell) (d : ℝ) (v : ColumnSpace L m)
    (a : ℕ) (σ : Fin 2) : SpaceSpinL2 L m :=
  let D := oneHoleSmoothFirstDerivatives L m z d
  ∑ i, ∑ j, SmoothMultiplier.mult L (D.d i j)
    (hardySectorGradient L (columnSlice v a σ) i j)

/-- The diagonal second derivative part of the mask commutator on the full column. -/
def diagonal {L : Lattice} {m : ℕ} (z : Cell) (d : ℝ) (v : ColumnSpace L m) :
    ColumnSpace L m :=
  let D := oneHoleSmoothDerivatives L m z d
  ∑ i, ∑ j, columnMult L (D.dd i j) v

/-- The input to these two operators is the width-δ/4 trace. Their
derivatives are those of the width-δ mask. -/
def commutatorSlice {L : Lattice} {m : ℕ} (z : Cell) (d : ℝ) (v : ColumnSpace L m)
    (a : ℕ) (σ : Fin 2) : SpaceSpinL2 L m :=
  gradientSlice z d v a σ + (1/2 : ℝ) • columnSlice (diagonal z d v) a σ

end ThermalCrystals.Ground.AnnularResidual
