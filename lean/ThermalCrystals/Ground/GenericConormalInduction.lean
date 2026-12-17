import ThermalCrystals.Ground.GenericConormalWeak
import ThermalCrystals.Ground.GenericAngularTailLimits

/-! # The finite conormal induction and its padded count budget -/

noncomputable section
namespace ThermalCrystals.Ground.ColumnEngine

/-- The unweighted step at degree zero precedes every weighted angular estimate. -/
inductive ConormalStage
  | base
  | weighted (k : ℕ)
  deriving DecidableEq

def ConormalStage.slot : ConormalStage → ℕ
  | .base => 0
  | .weighted k => k+1

/-- The order of the x fields is retained. The second word specifies the ordered
Cartesian derivatives in the y tag, including repeated or different directions. -/
structure ConormalIndex where
  word : List ConormalGenerator
  transverse : List (Fin 3)
  stage : ConormalStage

def ConormalIndex.admissible (i : ConormalIndex) (j₀ m₀ : ℕ) : Prop :=
  i.word.length ≤ j₀ ∧ i.transverse.length ≤ 2 ∧ i.stage.slot ≤ m₀+2

/-- Consecutive positions consume consecutive chart and spectator-mask pads. -/
def ConormalIndex.rank (i : ConormalIndex) (m₀ : ℕ) : ℕ :=
  (3*i.word.length+i.transverse.length)*(m₀+3)+i.stage.slot

/-- Number of levels with maximum word j₀, all three y orders and angular levels
base, weighted zero, …, weighted (m₀+1). -/
def conormalDepth (j₀ m₀ : ℕ) := (j₀+1)*3*(m₀+3)

theorem ConormalIndex.rank_lt_depth {i : ConormalIndex} {j₀ m₀ : ℕ} (hi : i.admissible j₀ m₀) :
    i.rank m₀ < conormalDepth j₀ m₀ := by
  obtain ⟨hw,hy,hk⟩ := hi
  unfold rank conormalDepth
  have h : 3*i.word.length+i.transverse.length+1 ≤ (j₀+1)*3 := by omega
  calc _ < (3*i.word.length+i.transverse.length+1)*(m₀+3) := by
         simp only [Nat.add_mul,one_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right _ h

end ThermalCrystals.Ground.ColumnEngine
