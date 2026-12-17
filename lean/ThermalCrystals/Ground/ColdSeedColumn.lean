import ThermalCrystals.Ground.ColdYColumn
import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.LiftColumnOrder
import ThermalCrystals.Ground.LiftReceiverRow
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox

/-! # A single X column for all seeds with the same root

The comparison precedes the observation A. Weak uniqueness determines
the receiver rows, so neither A nor the form evaluation has to be
injective.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Cut an ambient receiver row on both axes, retaining the mask J. -/
def maskedReceiver {n : ℕ} (J : H →L[ℝ] H) (χ : Cutoff n) (η : Cutoff 3)
    (r : Column 3 (Column n H)) : Column 3 (Column n H) :=
  let X := tagCutMap (H := H) χ
  let K := J.compLpL 2 (volume : Measure (Space n))
  cutColumn η (K.compLpL 2 volume (X.compLpL 2 volume r))

/-- The X column that the physical state must realize. -/
def seedColumn {n : ℕ} (I : F →L[ℝ] H) (J : H →L[ℝ] H) (χ : Cutoff n) (η : Cutoff 3)
    {u : Column 3 (Column n H)} (seed : YSeed I u) (v : List (Fin 3)) :
    Column n (Column 3 H) :=
  SliceTransport.inXOrder (maskedReceiver J χ η
    (receiverRow (energyValue (n := n) I) seed.root seed.first v))

/-- The first mask J acts before transposition. The observation A
acts afterwards. A physical state still has to realize the X column. -/
def SeedReads {n : ℕ} (I : F →L[ℝ] H) (A J : H →L[ℝ] H) (α : Cutoff n) (β : Cutoff 3)
    {f : Space n × Phys → H} (seed : YSeed I (topZeroBox α β f))
    (W : List (Fin 3) → Space n × Phys → H) : Prop :=
  ∀ (χ : Cutoff n) (η : Cutoff 3) (Ω : Set Phys), IsOpen Ω →
    (∀ x ∈ tsupport (⇑χ), α x = 1) → (∀ y ∈ Ω, β y = 1) → tsupport (⇑η) ⊆ Ω →
    ∀ v : List (Fin 3), v.length ≤ 2 →
      (A.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (seedColumn I J χ η seed v) =
        m1_box χ η (W v)

end ThermalCrystals.Ground.ColdGain
