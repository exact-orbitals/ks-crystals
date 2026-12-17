import ThermalCrystals.Ground.ColdMeasuredWeight
import ThermalCrystals.Ground.ColdOrderedCount
import ThermalCrystals.Ground.ColdSeedColumn

/-! # Both measurements on a single seed state -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

local notation "Word" => List (Fin 3)
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- Factor the gate once, before choosing either X cutoff. The same
factor identifies the observed value and bounds its rows. Only the
inner loss also reads the count from this seed. -/
theorem measuredSeedRows {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J T B Count : H →L[ℝ] H) (r : ℝ) {P N₀ : H →L[ℝ] H} (hT : ‖T‖ ≤ 1)
    {n : ℕ} {Q F : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {I : Q →L[ℝ] H} {X : F →L[ℝ] Column 3 H}
    {α : Cutoff n} {β : Cutoff 3} {f : Space n × Phys → H}
    {s : YSeed I (topZeroBox α β f)} :
    let N := Real.sqrt r • N₀
    ∀ gate : Gate X, gate.observe = obs P → gate.loss = obs N →
    ((∀ v, P v = T (B v)) ∧ (∀ v, N₀ v = B v + Count v)) →
    ∀ (η : Cutoff 3) {O : Set Phys}, IsOpen O →
      (∀ y ∈ O, β y = 1) → tsupport (⇑η) ⊆ O →
    ∀ {p : ℕ} {U V : List (Fin n) → Word → Space n × Phys → H} {C D : ℝ},
      IsMixedSobolevJet p 2 U → mixedJetNormSq U p 2 ≤ C^2 →
      IsMixedSobolevJet p 2 V → mixedJetNormSq V p 2 ≤ D^2 →
      SeedReads I B J α β (f := f) s (U []) →
      SeedReads I Count J α β (f := f) s (V []) →
    (∀ z, gate.observe z = (obs T) ((obs B) z)) ∧
    ∀ χ ξ : Cutoff n, (∀ x ∈ tsupport (⇑χ), ξ x = 1) →
      (∀ x ∈ tsupport (⇑ξ), α x = 1) →
    ∀ {v : Word}, v.length ≤ 2 → ∀ {w : energyGraph n X},
      energyValue X w = seedColumn I J ξ η s v →
      gate.CutRows p χ w (m1_box χ η (fun t => T (U [] v t)))
        (topZeroBoxCost ξ η |C|) (topZeroBoxCost χ η |C|)
        (fun a => |Real.sqrt r| * (topZeroBoxCost χ η |C| a + topZeroBoxCost χ η |D| a)) := by
  intro N gate hObs hLoss actions η O ho flatY sub p U V C D jet cap count size read readCount
  -- Fix the two ambient maps before forming any nested L² columns.
  rcases gate with ⟨form, O₁, L₁, commute, symm, localize⟩
  change O₁ = obs P at hObs
  change L₁ = obs N at hLoss
  subst O₁ L₁
  have factor (z : Column 3 H) : (obs P) z = (obs T) ((obs B) z) :=
    ColumnTransport.factor B T P actions.1 z
  have add : N = Real.sqrt r • (B + Count) :=
    ContinuousLinearMap.ext fun x => congrArg (fun z : H => Real.sqrt r • z) (actions.2 x)
  have rows := measuredWeightRows (n := n) (p := p)
    B Count T P N (Real.sqrt r) hT factor add
  refine ⟨factor, ?_⟩
  intro χ ξ flat flatX v hv w hit
  have applyHit (A : H →L[ℝ] H) :=
    congrArg ((obs A).compLpL 2 (volume : Measure (Space n))) hit
  have wide := (applyHit B).trans (read ξ η O ho flatX flatY sub v hv)
  have companion := (applyHit Count).trans (readCount ξ η O ho flatX flatY sub v hv)
  have main := boxCutRows X (obs B) χ ξ η flat jet cap hv (w := w) wide
  have other := boxCutRows X (obs Count) χ ξ η flat count size hv (w := w) companion
  let u := energyValue X (cutEnergy X χ w)
  have value := observeBoxOfFactor (obs B) T (obs P) factor
    (χ := χ) (η := η) (u := u) (f := U [] v) (jet.memLp [] v (by simp) hv) main.2.1
  exact ⟨rows.1 (energyValue X w) main.1, value, rows.1 u main.2.2,
    rows.2 u main.2.2 other.2.2⟩

end ThermalCrystals.Ground.ColdGain
