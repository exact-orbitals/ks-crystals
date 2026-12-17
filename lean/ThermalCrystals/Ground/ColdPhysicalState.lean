import ThermalCrystals.Ground.ColdSeedState
import ThermalCrystals.Ground.PhysicalSecondTagValue

/-! # Measure the selected state once

The tensor and source need the identity of the selected state. The cut
estimate must refer to that very state. Prove this for any measurement
before choosing the physical domain, so the column argument is shared
by the root, first derivatives and ordered pairs.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

section
variable {m : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : Q →L[ℝ] H) (J : H →L[ℝ] H) (ξ : Cutoff m) (η : Cutoff 3)

/-- Keep the identity and measurement on the same witness at each word. -/
def MeasuredWords {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : E →L[ℝ] Column 3 H) : Prop :=
  ∀ {u : Column 3 (Column m H)} (seed : YSeed I u), YEnergyRows I J ξ η seed →
  ∀ read : List (Fin 3) → energyGraph m X → Prop,
  (∀ {v : List (Fin 3)}, v.length ≤ 2 → ∀ {w : energyGraph m X},
    energyValue X w = seedColumn I J ξ η seed v → read v w) →
  let measuredAt := fun v : List (Fin 3) =>
    ∃ w : energyGraph m X, energyValue X w = seedColumn I J ξ η seed v ∧ read v w
  ∀ v : List (Fin 3), v.length ≤ 2 → measuredAt v

private theorem measuredWordsOfChart (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (chart : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B)) :
    MeasuredWords I J ξ η ((energyValue (n := 3) I).comp chart.toGraph.toContinuousLinearMap) := by
  unfold MeasuredWords
  intro u seed rows read measured measuredAt v hv
  obtain ⟨w, hit⟩ := rows.states chart v hv
  exact ⟨w, hit, measured (v := v) hv (w := w) hit⟩

end

open PhysicalBoundary GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "H₀" => ColumnSpace' (Λ.supercell l hl) n

-- Fix the evaluation first. Keeping the coefficient and domain arbitrary
-- here avoids unfolding the physical form while checking the state argument.
private theorem onPhysicalDomain {m : ℕ} (J : H₀ →L[ℝ] H₀) (ξ : Cutoff m) (η : Cutoff 3)
    (B : Lp (Q.Carrier →L[ℝ] Q.Carrier) ∞ (volume : Measure Phys))
    (chart : SecondTagDomainAt (Q.evaluation.restrictScalars ℝ) B) :
    MeasuredWords (Q.evaluation.restrictScalars ℝ) J ξ η
      ((energyValue (n := 3) (Q.evaluation.restrictScalars ℝ)).comp chart.toGraph.toContinuousLinearMap) :=
  measuredWordsOfChart (Q.evaluation.restrictScalars ℝ) J ξ η B chart

/-- The value identity and the supplied measurement hold on one physical
state for every word through order two. -/
theorem physicalMeasuredWords {m : ℕ} (F : PhysicalSecondTagFields Q a D K)
    (ha : 0 < a) (hD : 1 ≤ D) (J : H₀ →L[ℝ] H₀) (ξ : Cutoff m) (η : Cutoff 3) :
    MeasuredWords (Q.evaluation.restrictScalars ℝ) J ξ η (F.varyingValue ha hD) :=
  onPhysicalDomain (Q := Q) J ξ η (F.lp 0 Fin.elim0) (F.varyingDomain ha hD)

end ThermalCrystals.Ground.ColdGain
