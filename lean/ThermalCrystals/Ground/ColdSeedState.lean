import ThermalCrystals.Ground.ColdSeedEnergy
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose

/-! # Move the masked Y rows into the varying X graph

Transposition gives a representative that works in both orders.
Independence of representatives identifies the full ambient value
before applying the count observation.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

/-- Transport the specified row through a representative in both orders.
Only the two readings of the same function enter this argument. -/
private theorem transposeWitness {m : ℕ} {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (read : A → Column 3 (Column m H)) (value : B → Column m (Column 3 H))
    (move : ∀ z, ∃ (w : B) (f : Space m × Phys → H), MemLp f 2 volume ∧
      read z = topZeroOuter f ∧ value w = topZeroSlices f)
    (row : Column 3 (Column m H)) (rep : ∃ z, read z = row) :
    ∃ w, value w = SliceTransport.inXOrder row := by
  obtain ⟨z, hit⟩ := rep
  obtain ⟨w, f, mf, outer, inner⟩ := move z
  exact ⟨w, inner.trans (SliceTransport.inXOrder_eq mf (hit.symm.trans outer)).symm⟩

/-- Use the graph equivalence of the specified varying domain. No
derivatives of the pair in X order are assumed. -/
theorem YEnergyRows.states {m : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : Q →L[ℝ] H} {J : H →L[ℝ] H} {χ : Cutoff m} {η : Cutoff 3}
    {u : Column 3 (Column m H)} {s : YSeed I u} (rows : YEnergyRows I J χ η s)
    {B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B)) :
    let X := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    ∀ v : List (Fin 3), v.length ≤ 2 →
      ∃ w : energyGraph m X, energyValue X w = seedColumn I J χ η s v := by
  intro X v hv
  let V := energyValue (n := m) I
  exact transposeWitness (m := m) (H := H) (energyValue (n := 3) V) (energyValue (n := m) X)
    (m1_step_transpose_of_types (m := m) I B T)
    (maskedReceiver J χ η (receiverRow V s.root s.first v)) (rows v hv)

end ThermalCrystals.Ground.ColdGain
