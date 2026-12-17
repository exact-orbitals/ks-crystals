import ThermalCrystals.Ground.ColdPairBounds

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "Word" => List (Fin 3)
local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- The radial columns generate both the cutoff drift and the adjoint part
of the flux. Both letter contributions remain when the indices coincide. -/
theorem pairDriftFluxRows {n q : ℕ} (I : Q →L[ℝ] H) (hi : ‖I‖ ≤ 1)
    (R : E ≃L[ℝ] energyGraph 3 I) {D : ℝ} (hr : ‖R.toContinuousLinearMap‖ ≤ Real.sqrt D)
    (ξ : Cutoff n) (η : Cutoff 3) (ζ : ℝ) (j k : Fin 3)
    {U : List (Fin n) → Word → Space n × Phys → H} {C : ℝ}
    (tight : IsMixedSobolevJet q 2 U) (cost : mixedJetNormSq U q 2 ≤ C^2)
    (B₂ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (B₁ : Fin 3 → Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    {K : ℕ → ℝ} (h₁ : 0 ≤ K 1) (h₂ : 0 ≤ K 2)
    (pair : ∀ᵐ y ∂volume, ‖B₂ y‖ ≤ K 2)
    (axis : ∀ i, ∀ᵐ y ∂volume, ‖B₁ i y‖ ≤ K 1)
    {u uj uk : Column n (Column 3 Q)} {f₀ f₁ : List (Fin n) → ℝ}
    (hu : TopZeroHasRows q u f₀) (hj : TopZeroHasRows q uj f₁) (hk : TopZeroHasRows q uk f₁) :
    ∃ g₁ : Fin 3 → Column n (energyGraph 3 IdH),
      (∀ t, (energyValue (n := 3) IdH).compLpL 2 (volume : Measure (Space n)) (g₁ t) =
        cutColumn ξ (topZeroSlices (U [] [t]))) ∧
      let driftCol := pairDriftColumn ζ k g₁
      TopZeroHasRows q ((tagCutMap (cutDeriv j η)).compLpL 2 volume driftCol)
        (pairDriftCost ξ (cutDeriv j η) ζ C k) ∧
      TopZeroHasRows q (m1ModeFlux I R η j driftCol (cutColumn ξ (topZeroSlices (U [] [j,k])))
        B₂ (B₁ k) (B₁ j) u uj uk) (pairFluxCost ξ η ζ C D k (K 1) (K 2) f₀ f₁ f₁) := by
  have rows := pairDriftRows (n := n) (p := q) I R.toContinuousLinearMap (D := D) hr
    ξ η ζ j k (U := U) (C := C) tight cost
  exact rows.elim fun g₁ data =>
    let d := pairDriftColumn ζ k g₁
    have bounds := data.2.2
    have flux := pairFluxRows (n := n) (p := q) I hi R (D := D) hr
      ξ η ζ j k (U := U) (C := C) tight cost (d := d) bounds.2
      B₂ (B₁ k) (B₁ j) (K₁ := K 1) (K₂ := K 2) h₁ h₂ pair (axis k) (axis j)
      (u := u) (uj := uj) (uk := uk) (f := f₀) (fj := f₁) (fk := f₁) hu hj hk
    ⟨g₁, data.1, bounds.1, flux⟩

end ThermalCrystals.Ground.ColdGain
