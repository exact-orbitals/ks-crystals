module

public import ThermalCrystals.Ground.ConormalWeak
public import ThermalCrystals.Ground.AngularRegularization

/-! # The finite conormal induction and the number of nested cutoffs -/

@[expose] public noncomputable section
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The unweighted step at degree zero precedes every weighted angular estimate. -/
inductive ConormalStage
  | base
  | weighted (k : ℕ)
  deriving DecidableEq

/-- The position of the unweighted or angular degree stage in the ordered sequence. -/
def ConormalStage.position : ConormalStage → ℕ
  | .base => 0
  | .weighted k => k+1

/-- The order of the x fields is retained. The second word specifies the ordered
Cartesian derivatives in the y tag, including repeated or different directions. -/
structure ConormalIndex where
  word : List ConormalGenerator
  transverse : List (Fin 3)
  stage : ConormalStage

/-- The finite degree bounds for the conormal, transverse and angular derivative indices. -/
def ConormalIndex.admissible (i : ConormalIndex) (j₀ m₀ : ℕ) : Prop :=
  i.word.length ≤ j₀ ∧ i.transverse.length ≤ 2 ∧ i.stage.position ≤ m₀+2

/-- Consecutive derivative indices correspond to consecutive chart and spectator cutoffs. -/
def ConormalIndex.rank (i : ConormalIndex) (m₀ : ℕ) : ℕ :=
  (3*i.word.length+i.transverse.length)*(m₀+3)+i.stage.position

end ThermalCrystals.Ground.ColumnRegularity
