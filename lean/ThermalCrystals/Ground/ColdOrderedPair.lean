import ThermalCrystals.Ground.ColdCountData
import ThermalCrystals.Ground.ColdLowerForm
import ThermalCrystals.Ground.ColdOrderedPairSource

/-! # Ordered X rows of the physical Y pair

The tested equation fixes the drift sum and the flux. Apply both
bounds to those witnesses before localizing the same observed state.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ}
local notation "Word" => List (Fin n)

/-- The outer observation a controls the cutoff error. The inner observation
b and loss l have separate budgets. Both first letters contribute on the diagonal. -/
def orderedPairCost (p : ℕ) (χ ξ : Cutoff n) (η : Cutoff 3)
    (κ ζ C₀ C G D K₁ K₂ : ℝ)
    (f₀ f₁ a b l : Word → ℝ) (j k : Fin 3) : Word → ℝ :=
  let g := orderedPairSourceCost p ξ η κ ζ (C₀ + ζ^2/2) C G j k
  let s := pairFluxCost ξ η ζ C D k K₁ K₂ f₀ f₁ f₁
  nextCost (p+1) b (orderedGateCost p χ a b l (orderedCutCost p χ g) (orderedCutCost (p+1) χ s))

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Sheet" => Word → List (Fin 3) → Space n × Phys → H

/-- The equation and both estimates share the ordered drift and the signed flux.
The observed value belongs to the same state on the outer X window. -/
structure PairTensorOnWindow {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : E →L[ℝ] Column 3 H} (P : Gate X) {L : ℝ} (win : CountWindows L n)
    (w : energyGraph n X) (κ ζ C₀ : ℝ) (j k : Fin 3) (V Y : Sheet)
    (q : ℕ) (C D K₁ K₂ : ℝ) (f₀ f₁ : Word → ℝ) where
  d : Column n (Column 3 H)
  S : Column n E
  law : M1ReceiverXTensor X P.form (win.domain \ {0}) w
      ((tagCutMap win.η).compLpL 2 volume (topZeroSlices (Y [] [j,k])) +
        (m1ModeOrdinary X P.observe w κ (C₀ + ζ^2/2) +
          (tagCutMap (cutDeriv j win.η)).compLpL 2 volume d)) S
  atPair : P.observe.compLpL 2 volume (energyValue X w) = m1_box win.ξ win.η (V [] [j,k])
  driftRows : TopZeroHasRows q ((tagCutMap (cutDeriv j win.η)).compLpL 2 volume d)
    (pairDriftCost win.ξ (cutDeriv j win.η) ζ C k)
  fluxRows : TopZeroHasRows q S (pairFluxCost win.ξ win.η ζ C D k K₁ K₂ f₀ f₁ f₁)

/-- The measured jet V supplies the X drift. The observations on w
and its cutoff also cover a loss involving another weight. -/
theorem orderedPairRows {p : ℕ} (I : Q →L[ℝ] H)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (chart : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    {D : ℝ} (hD : 1 ≤ D)
    (bounds : ∀ᵐ y ∂volume, ∀ z : Q, (1/D) * ‖z‖^2 ≤ inner ℝ (B y z) z ∧
      inner ℝ (B y z) z ≤ D * ‖z‖^2)
    (hn : 2 < n) (short : 2*p < n)
    {L : ℝ} (win : CountWindows L n) (κ ζ C₀ K₁ K₂ : ℝ) (f₀ f₁ : Word → ℝ) (j k : Fin 3) :
    let X := (energyValue (n := 3) I).comp chart.toGraph.toContinuousLinearMap
    ∀ (P : Gate X), Function.Injective X → ∀ {V Y : Sheet} {C G : ℝ},
      IsMixedSobolevJet (p+1) 2 V → mixedJetNormSq V (p+1) 2 ≤ C^2 →
      IsMixedSobolevJet p 2 Y → mixedJetNormSq Y p 2 ≤ G^2 →
      ∀ {w : energyGraph n X} {a b l : Word → ℝ},
        P.CutRows (p+1) win.χ w (m1_box win.χ win.η (V [] [j,k])) a b l →
        Nonempty (PairTensorOnWindow P win w κ ζ C₀ j k V Y (p+1) C D K₁ K₂ f₀ f₁) →
        TopZeroHasRows (p+2) (m1_box win.χ win.η (V [] [j,k]))
          (orderedPairCost p win.χ win.ξ win.η κ ζ C₀ C G D K₁ K₂ f₀ f₁ a b l j k) := by
  intro X P inj V Y C G tight cost source bound w a b l measured pair
  refine pair.elim fun data => ?_
  have ordinary := orderedPairSourceRows hn short X P.observe w win.ξ win.η κ ζ
    (C₀ + ζ^2/2) j k tight cost data.atPair source bound data.driftRows
  exact (orderedGateRows (p := p) I B chart hD bounds hn P inj win.isOpen win.χ win.inside
    (w := w) measured data.law
    (orderedCutRows win.χ ordinary) (orderedCutRows win.χ data.fluxRows)).2

end ThermalCrystals.Ground.ColdGain
