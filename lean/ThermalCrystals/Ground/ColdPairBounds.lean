import ThermalCrystals.Ground.ColdLocalizeRow
import ThermalCrystals.Ground.LiftModeTerms
import ThermalCrystals.Ground.ColdPairDrift

/-! # Bounds for one ordered pair before X localization

For each Y component one Hardy estimate supplies both terms in the
cutoff split. The ordinary source and the adjoint flux use the same
kinetic representatives at every available X order.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "Word" => List (Fin 3)
local notation "IdH" => ContinuousLinearMap.id ℝ H

def pairDriftCost {n : ℕ} (ξ : Cutoff n) (η : Cutoff 3) (ζ C : ℝ) (k : Fin 3)
    (a : List (Fin n)) : ℝ :=
  ∑ t, cutoffSize η * (m1DriftCost ζ t k * m1KineticCost ξ C a)

def pairDualCost {n : ℕ} (ξ : Cutoff n) (η : Cutoff 3) (ζ C D : ℝ) (k : Fin 3)
    (a : List (Fin n)) : ℝ :=
  ∑ t, (Real.sqrt 2 * Real.sqrt D) *
    (cutoffSize η * (m1DriftCost ζ t k * m1KineticCost ξ C a))

omit [CompleteSpace H] in
private theorem sumThrough {n p : ℕ} (A : Column n H →L[ℝ] Column n E)
    (f : Fin 3 → Column n H) (cost : Fin 3 → List (Fin n) → ℝ)
    (row : ∀ i, TopZeroHasRows p (A (f i)) (cost i)) :
    TopZeroHasRows p (A (∑ i, f i)) (fun a => ∑ i, cost i a) := by
  rw [map_sum]
  exact topZero_rows_sum _ cost row

/-- The outer derivative j remains on the cutoff or the test, even when j = k.
Both terms retain the full X order p of the kinetic jet. -/
theorem pairDriftRows {n p : ℕ} (I : Q →L[ℝ] H) (R : E →L[ℝ] energyGraph 3 I)
    {D : ℝ} (hr : ‖R‖ ≤ Real.sqrt D) (ξ : Cutoff n) (η : Cutoff 3) (ζ : ℝ) (j k : Fin 3)
    {U : List (Fin n) → Word → Space n × Phys → H} {C : ℝ}
    (jet : IsMixedSobolevJet p 2 U) (cap : mixedJetNormSq U p 2 ≤ C^2) :
    ∃ g : Fin 3 → Column n (energyGraph 3 IdH),
      (∀ t, (energyValue (n := 3) IdH).compLpL 2 (volume : Measure (Space n)) (g t) = cutColumn ξ (topZeroSlices (U [] [t]))) ∧
      (∀ t i, (energyGradient (n := 3) IdH i).compLpL 2 (volume : Measure (Space n)) (g t) =
        cutColumn ξ (topZeroSlices (U [] [i,t]))) ∧
      let d := pairDriftColumn ζ k g
      TopZeroHasRows p ((tagCutMap (cutDeriv j η)).compLpL 2 volume d)
        (pairDriftCost ξ (cutDeriv j η) ζ C k) ∧
      TopZeroHasRows p (((energyGradient I j).comp R).adjoint.compLpL 2 volume
        ((tagCutMap η).compLpL 2 volume d)) (pairDualCost ξ η ζ C D k) := by
  let data := fun t => m1_drift_rows I R hr ξ η ζ t j k jet cap
  let g := fun t => (data t).choose
  refine ⟨g, fun t => (data t).choose_spec.1, fun t => (data t).choose_spec.2.1, ?_⟩
  let u := fun t => (m1DriftStep IdH ζ t k).compLpL 2 (volume : Measure (Space n)) (g t)
  let cut := fun (θ : Cutoff 3) => (tagCutMap (H := H) θ).compLpL 2 (volume : Measure (Space n))
  let dual := ((energyGradient (n := 3) I j).comp R).adjoint.compLpL 2 (volume : Measure (Space n))
  exact ⟨sumThrough (p := p) (cut (cutDeriv j η)) u
      (fun t a => cutoffSize (cutDeriv j η) * (m1DriftCost ζ t k * m1KineticCost ξ C a))
      (fun t => (data t).choose_spec.2.2.1),
    sumThrough (p := p) (dual.comp (cut η)) u
      (fun t a => (Real.sqrt 2 * Real.sqrt D) *
        (cutoffSize η * (m1DriftCost ζ t k * m1KineticCost ξ C a)))
      (fun t => (data t).choose_spec.2.2.2)⟩

def pairFluxCost {n : ℕ} (ξ : Cutoff n) (η : Cutoff 3) (ζ C D : ℝ) (k : Fin 3)
    (K₁ K₂ : ℝ) (f fj fk : List (Fin n) → ℝ) (a : List (Fin n)) : ℝ :=
  pairDualCost ξ η ζ C D k a + (m1ChartCost η * Real.sqrt D) * (topZeroCutCost ξ a * |C|) +
    (Real.sqrt D * K₂ * f a + Real.sqrt D * K₁ * fj a + Real.sqrt D * K₁ * fk a)

/-- The three form contributions use the same once-weighted lower rows
through X order p. At j = k the last two terms are both retained. -/
theorem pairFluxRows {n p : ℕ} (I : Q →L[ℝ] H) (hi : ‖I‖ ≤ 1)
    (R : E ≃L[ℝ] energyGraph 3 I) {D : ℝ} (hr : ‖R.toContinuousLinearMap‖ ≤ Real.sqrt D)
    (ξ : Cutoff n) (η : Cutoff 3) (ζ : ℝ) (j k : Fin 3)
    {U : List (Fin n) → Word → Space n × Phys → H} {C : ℝ}
    (jet : IsMixedSobolevJet p 2 U) (cap : mixedJetNormSq U p 2 ≤ C^2)
    {d : Column n (Column 3 H)}
    (drift : TopZeroHasRows p (((energyGradient I j).comp R.toContinuousLinearMap).adjoint.compLpL
      2 volume ((tagCutMap η).compLpL 2 volume d)) (pairDualCost ξ η ζ C D k))
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    {K₁ K₂ : ℝ} (p₁ : 0 ≤ K₁) (p₂ : 0 ≤ K₂)
    (b₂ : ∀ᵐ y ∂volume, ‖B₂ y‖ ≤ K₂)
    (bk : ∀ᵐ y ∂volume, ‖Bk y‖ ≤ K₁) (bj : ∀ᵐ y ∂volume, ‖Bj y‖ ≤ K₁)
    {u uj uk : Column n (Column 3 Q)} {f fj fk : List (Fin n) → ℝ}
    (hu : TopZeroHasRows p u f) (hj : TopZeroHasRows p uj fj) (hk : TopZeroHasRows p uk fk) :
    TopZeroHasRows p (m1ModeFlux I R η j d (cutColumn ξ (topZeroSlices (U [] [j,k])))
      B₂ Bk Bj u uj uk) (pairFluxCost ξ η ζ C D k K₁ K₂ f fj fk) := by
  let T : energyGraph 3 I →L[ℝ] Column 3 Q := energyTransverse (n := 3) I
  let A : E →L[ℝ] energyGraph 3 I := R.toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := energyTransverse_norm_le (n := 3) I
  have contract : ‖T‖ * ‖A‖ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg A) hT
  have bound : ‖T.comp A‖ ≤ Real.sqrt D :=
    (T.opNorm_comp_le A).trans (contract.trans hr)
  have form := m1_form_three (m := n) (p := p) (D := D) (T.comp A) bound
    B₂ Bk Bj p₁ p₂ b₂ bk bj hu hj hk
  have chart := m1_chart_rows (n := n) (p := p) (D := D) (C := C)
    I hi A hr ξ η j k jet cap
  have kinetic := topZero_rows_add (n := n) (p := p) (H := E) drift chart
  have total := topZero_rows_add (n := n) (p := p) (H := E) kinetic form
  exact total

end ThermalCrystals.Ground.ColdGain
