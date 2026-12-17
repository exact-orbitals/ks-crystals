import ThermalCrystals.Ground.ColdOrderedTranspose
import ThermalCrystals.Ground.ColdSeedColumn
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Errors
import ThermalCrystals.Ground.LiftRowOrder

/-! # The Y localization error of the root and first letters

Both derivatives of η stay on its support. The X order is inherited
from the measured jet, even when the first letter uses an ordered Y pair.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin 3)
local notation "Joint" => Column 3 (Column n H)
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

local notation "XColumn" => Column n (Column 3 H)

private theorem absorbReceiver (B J : H →L[ℝ] H) (absorb : B.comp J = B)
    (ξ : Cutoff n) (η : Cutoff 3) (r : Joint) :
    (obsX (obs B)) (sourceOrder (maskedReceiver J ξ η r)) =
      (obsX (obs B)) (sourceOrder (cutColumn η ((obs (tagCutMap (H := H) ξ)) r))) := by
  let u : Joint := (obs (tagCutMap (H := H) ξ)) r
  let A : Column n H →L[ℝ] Column n H := obsX B
  let K : Column n H →L[ℝ] Column n H := obsX J
  have point (x : H) : B x = B (J x) :=
    congrArg (fun T : H →L[ℝ] H => T x) absorb.symm
  have same : (obs A) u = (obs A) ((obs K) u) :=
    ColumnTransport.factor (n := 3) K A A (ColumnTransport.factor (n := n) J B B point) u
  have eq : (obs A) (cutColumn η ((obs K) u)) = (obs A) (cutColumn η u) :=
    (cutColumn_compLp A η ((obs K) u)).trans
      ((congrArg (cutColumn η) same.symm).trans (cutColumn_compLp A η u).symm)
  exact (sourceOrder_map B (maskedReceiver J ξ η r)).trans
    ((congrArg (sourceOrder (n := n) (H := H)) eq).trans
      (sourceOrder_map B (cutColumn η u)).symm)

omit [CompleteSpace F] in
/-- Expand the chart error before specializing to the nested energy graph. -/
private theorem observedChartErrorRows {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : F →L[ℝ] E) (L : Column 3 E →ₗ[ℝ] XColumn)
    (ξ : Cutoff n) (η : Cutoff 3) (C : ℝ) (z : energyGraph 3 V)
    (rows : ∀ θ : Cutoff 3, tsupport (⇑θ) ⊆ tsupport (⇑η) →
      TopZeroHasRows p (L (cutColumn θ (energyValue V z))) (topZeroBoxCost ξ θ C) ∧
      ∀ j, TopZeroHasRows p (L (cutColumn θ (energyGradient V j z))) (topZeroBoxCost ξ θ C)) :
    TopZeroHasRows p (L (chartError V η z)) (topZeroYErrorCost ξ η C) := by
  simp only [chartError, map_sum, map_add, map_smul]
  refine topZero_rows_sum _
    (fun j b => topZeroBoxCost ξ (cutDeriv j η) C b +
      |(1/2 : ℝ)| * topZeroBoxCost ξ (cutDeriv j (cutDeriv j η)) C b) ?_
  intro j
  have sub := firstLift_cut_support η j
  exact topZero_rows_add ((rows _ sub).2 j)
    (topZero_rows_smul (1/2) (rows _ ((firstLift_cut_support _ j).trans sub)).1)

/-- Transfer the measured rows to any representative of the projected
receiver family. No choice of an energy graph enters the transfer. -/
private theorem projectedReceiverRows {p : ℕ} (B J : H →L[ℝ] H) (absorb : B.comp J = B)
    (ξ : Cutoff n) (η : Cutoff 3) (R : Word → Joint)
    {U : List (Fin n) → Word → Space n × Phys → H} {D : ℝ}
    (jet : IsMixedSobolevJet p 2 U) (cap : mixedJetNormSq U p 2 ≤ D^2)
    (read : ∀ θ : Cutoff 3, tsupport (⇑θ) ⊆ tsupport (⇑η) →
      ∀ b : Word, b.length ≤ 2 →
        (obsX (obs B)) (SliceTransport.inXOrder (maskedReceiver J ξ θ (R b))) =
          m1_box ξ θ (U [] b)) :
    let K : Column n H →L[ℝ] Column n H := tagCutMap ξ
    let L : Joint →ₗ[ℝ] XColumn :=
      (obsX (obs B)).toLinearMap.comp (sourceOrder (n := n) (H := H))
    ∀ θ : Cutoff 3, tsupport (⇑θ) ⊆ tsupport (⇑η) →
      ∀ b : Word, b.length ≤ 2 → ∀ y : Joint, y = (obs K) (R b) →
        TopZeroHasRows p (L (cutColumn θ y)) (topZeroBoxCost ξ θ |D|) := by
  intro K L θ sub b hb y hy
  have measured : TopZeroHasRows p (m1_box ξ θ (U [] b)) (topZeroBoxCost ξ θ |D|) :=
    topZero_mixed_rows_budget ξ θ jet b hb (abs_nonneg D) (by rw [sq_abs]; exact cap)
  have hit : (obsX (obs B)) (sourceOrder (maskedReceiver J ξ θ (R b))) =
      m1_box ξ θ (U [] b) := read θ sub b hb
  have eq : L (cutColumn θ y) = m1_box ξ θ (U [] b) :=
    (congrArg L (congrArg (cutColumn (H := Column n H) θ) hy)).trans
      ((absorbReceiver B J absorb ξ θ (R b)).symm.trans hit)
  exact TopZeroHasRows.of_eq eq measured

/-- The chart error uses the projected receiver rows through order two.
Only the value and first derivatives of the selected graph state enter. -/
theorem orderedYError {p : ℕ} (V : F →L[ℝ] Column n H)
    (B J : H →L[ℝ] H) (absorb : B.comp J = B)
    (ξ : Cutoff n) (η : Cutoff 3) (R : Word → Joint)
    {U : List (Fin n) → Word → Space n × Phys → H} {D : ℝ}
    (jet : IsMixedSobolevJet p 2 U) (cap : mixedJetNormSq U p 2 ≤ D^2)
    (read : ∀ θ : Cutoff 3, tsupport (⇑θ) ⊆ tsupport (⇑η) →
      ∀ b : Word, b.length ≤ 2 →
        (obsX (obs B)) (SliceTransport.inXOrder (maskedReceiver J ξ θ (R b))) =
          m1_box ξ θ (U [] b)) :
    let K : Column n H →L[ℝ] Column n H := tagCutMap ξ
    ∀ (X : F →L[ℝ] F)
      (cx : V.comp X = K.comp V) (w : energyGraph 3 V)
      (v : Word), v.length ≤ 1 → energyValue V w = R v →
      (∀ j, energyGradient V j w = R (j :: v)) →
      TopZeroHasRows p ((obs B).compLpL 2 (volume : Measure (Space n)) (sourceOrder
        (chartError V η (transverseMask V X K cx w))))
        (topZeroYErrorCost ξ η |D|) := by
  intro K X cx w v hv value grad
  let L : Joint →ₗ[ℝ] XColumn :=
    (obsX (obs B)).toLinearMap.comp (sourceOrder (n := n) (H := H))
  have rows := projectedReceiverRows B J absorb ξ η R jet cap read
  let z : energyGraph 3 V := transverseMask V X K cx w
  have val : energyValue V z = (obs K) (R v) :=
    (transverseMask_value V X K cx w).trans (congrArg (obs K) value)
  have der (j : Fin 3) : energyGradient V j z = (obs K) (R (j :: v)) :=
    (transverseMask_gradient V X K cx w j).trans (congrArg (obs K) (grad j))
  refine observedChartErrorRows (n := n) (H := H) (p := p) (F := F)
    (E := Column n H) V L ξ η |D| z ?_
  intro θ sub
  exact ⟨rows θ sub v (hv.trans (by decide)) (energyValue V z) val,
    fun j => rows θ sub (j :: v) (Nat.succ_le_succ hv) (energyGradient V j z) (der j)⟩

end ThermalCrystals.Ground.ColdGain
