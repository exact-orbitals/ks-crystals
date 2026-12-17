import ThermalCrystals.Ground.ColdLetterRead
import ThermalCrystals.Ground.ColdXTensor

/-! # The signed X gain input on an intermediate first letter

The only lower form estimate used by this equation is for the root
on the very same window. The tensor law keeps the Y chart error in
the source. The first gain uses only the norm of this source.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

section

variable {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X : E →L[ℝ] Column 3 H) (P : Gate X) (Ω : Set (Space n)) (w : energyGraph n X)

/-- The corrected Y source is observed once in X order. The same signed
flux supplies the tensor equation and its ordered X bounds. -/
def LetterTensorOnWindow (G : Column 3 (Column n H)) (p : ℕ) (d : List (Fin n) → ℝ) : Prop :=
  ∃ S : Column n E,
    M1ReceiverXTensor X P.form (Ω \ {0}) w
      (P.observe.compLpL 2 volume (SliceTransport.inXOrder G)) S ∧
    TopZeroHasRows p S d

end

variable {n : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def letterFluxCost (D K : ℝ) (b : List (Fin n) → ℝ) (v : List (Fin n)) : ℝ :=
  (Real.sqrt D * K) * b v

variable (I : Q →L[ℝ] H) (J : H →L[ℝ] H) (A : Q →L[ℝ] Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
local notation "V" => energyValue (n := n) I
local notation "N" => energyTransverse (n := n) I
local notation "L" => I.compLpL 2 (volume : Measure Phys)
local notation "Lx" => I.compLpL 2 (volume : Measure (Space n))
local notation "X" => ContinuousLinearMap.comp (energyValue (n := 3) I) T.toGraph.toContinuousLinearMap
local notation "Z" => ContinuousLinearMap.comp (energyTransverse (n := 3) I) T.toGraph.toContinuousLinearMap

/-- Bound the negative flux on the same form column q used by the Y equation.
Injectivity transfers all supplied X rows of the measured root to this column. -/
theorem letterFluxRows (inj : Function.Injective I)
    (O : Column 3 H →L[ℝ] Column 3 H) (C : Q →L[ℝ] Q)
    (lift : (L).comp (C.compLpL 2 volume) = O.comp L)
    (Bk : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    {D K : ℝ} (norm : ‖Z‖ ≤ Real.sqrt D) (hK : 0 ≤ K) (cap : ∀ᵐ y ∂volume, ‖Bk y‖ ≤ K)
    (η : Cutoff 3) (q : Column 3 (Column n Q))
    {p : ℕ} {b : List (Fin n) → ℝ} {u : Column n (Column 3 H)}
    (lower : LowerColumn I u b p)
    (read : O.compLpL 2 volume (SliceTransport.inXOrder ((Lx).compLpL 2 volume (cutColumn η q))) = u) :
    TopZeroHasRows p (-((m1FormFlux Z Bk).compLpL 2 volume (letterRoot C η q)))
      (letterFluxCost D K b) := by
  have root := lower.bound inj ((letterRootValue I C O lift η q).trans read)
  change TopZeroHasRows (H := T.Carrier) p _ (fun w => (Real.sqrt D * K) * b w)
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
    topZero_rows_smul (-1) (m1_form_one Z norm Bk hK cap root)

/-- The form gate and the lifted observation agree on the transverse column. -/
private theorem letterGateAction
    (inj : Function.Injective I) (P : Gate X) (C : Q →L[ℝ] Q)
    (lift : (L).comp (C.compLpL 2 volume) = P.observe.comp L)
    (z : T.Carrier) :
    (Z) (P.form z) = C.compLpL 2 volume ((Z) z) := by
  have read (a : T.Carrier) : (X) a = (L) ((Z) a) := energyValue_apply I (T.toGraph a)
  have gate : (X) (P.form z) = P.observe ((X) z) := DFunLike.congr_fun P.commute z
  exact columnInj I inj ((read (P.form z)).symm.trans (gate.trans
    ((congrArg P.observe (read z)).trans (DFunLike.congr_fun lift ((Z) z)).symm)))

open scoped ContDiff in
/-- Pair the X flux with the transverse column of the twice-gated graph test. -/
private theorem letterGraphPair
    (inj : Function.Injective I) (P : Gate X) (C : Q →L[ℝ] Q)
    (lift : (L).comp (C.compLpL 2 volume) = P.observe.comp L)
    (Bk : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (comm : ∀ᵐ y ∂volume, ∀ v z : Q, inner ℝ (Bk y v) (C z) = inner ℝ (Bk y (C v)) z)
    (η : Cutoff 3) (q : Column 3 (Column n Q))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : T.Carrier) :
    inner ℝ (cutColumn η (m1StepFlux N Bk q))
      ((xInsert I φ hs hc).compLpL 2 volume
        (energyTransverse I (T.toGraph (P.form (P.form z))))) =
      -inner ℝ (scalarTest φ hs hc (-((m1FormFlux Z Bk).compLpL 2 volume (letterRoot C η q))))
        (P.form z) :=
  letterFluxPair (n := n) (E := T.Carrier) I Z Bk C P.form
    (letterGateAction I B T inj P C lift) comm η q φ hs hc z

/-- Identify the measured root and first state separately. The tensor pairing
and the row bound use the same form column q. -/
private theorem letterTensorOfColumns
    (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (P : Gate X) (tight : (J.compLpL 2 (volume : Measure Phys)).comp P.observe = P.observe)
    (C : Q →L[ℝ] Q) (lift : (L).comp (C.compLpL 2 volume) = P.observe.comp L)
    (Bk : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (comm : ∀ᵐ y ∂volume, ∀ v z : Q, inner ℝ (Bk y v) (C z) = inner ℝ (Bk y (C v)) z)
    {D K : ℝ} (norm : ‖Z‖ ≤ Real.sqrt D) (hK : 0 ≤ K) (cap : ∀ᵐ y ∂volume, ‖Bk y‖ ≤ K)
    (Ω : Set (Space n)) (U : Set Phys) (ho : IsOpen U)
    (η : Cutoff 3) (sub : tsupport (⇑η) ⊆ U)
    (R : Column 3 (Column n H)) (w : energyGraph n X)
    {u : Column n (Column 3 H)} {p : ℕ} {b : List (Fin n) → ℝ}
    (lower : LowerColumn I (P.observe.compLpL 2 volume u) b p)
    (v : energyGraph 3 V) (q : Column 3 (Column n Q))
    (read : SliceTransport.inXOrder ((Lx).compLpL 2 volume (cutColumn η q)) = u)
    (value : energyValue X w = SliceTransport.inXOrder
      ((J.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
        (energyValue V (cutEnergy V η v))))
    (law : M1FirstTensor V (receiverSeedXField N B) (energyMaskMap (m := n) I inj A J cmp)
      U v R (m1StepFlux N Bk q)) :
    LetterTensorOnWindow X P Ω w (cutColumn η R - chartError V η v)
      p (letterFluxCost D K b) := by
  have rows := letterFluxRows I B T inj P.observe C lift Bk norm hK cap η q lower
    (congrArg (P.observe.compLpL 2 (volume : Measure (Space n))) read)
  have pair := letterGraphPair I B T inj P C lift Bk comm η q
  have tensor := receiverSignedXTensor (n := n) I J A B T inj cmp sym loc P tight
    (Ω \ {0}) U ho η sub v R (m1StepFlux N Bk q) _ law pair w value
  exact ⟨_, tensor, rows⟩

/-- The signed equation uses the same X cutoff on the root and on the letter.
The ordinary term is corrected in Y before it is observed in X. -/
def FirstLetterTransfer {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : E →L[ℝ] Column n H) (Z₀ : E →L[ℝ] Column n Q) (G Y : E →L[ℝ] E)
    (Bk : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (U : Set Phys) (ξ : Cutoff n) (η : Cutoff 3)
    (cx : W.comp Y = (tagCutMap ξ).comp W) (u v : energyGraph 3 W)
    (R : Column 3 (Column n H)) (out : Column 3 (Column n H) → Prop) : Prop :=
  let cut := transverseMask (n := 3) W Y (tagCutMap ξ) cx
  let q := (Z₀.comp G).compLpL 2 volume (energyTransverse W (cut u))
  M1FirstTensor W (receiverSeedXField Z₀ B) G U (cut v) R (m1StepFlux Z₀ Bk q) →
    out (cutColumn η R - chartError W η (cut v))

/-- The root determines the flux column and the first letter determines the
state value. Align both before specializing the transverse graph. -/
private theorem transferOfColumns {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : E →L[ℝ] Column n H) (Z₀ : E →L[ℝ] Column n Q) (G Y : E →L[ℝ] E)
    (Bk : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (U : Set Phys) (ξ : Cutoff n) (η : Cutoff 3)
    (cx : W.comp Y = (tagCutMap ξ).comp W) (u v : energyGraph 3 W)
    (R : Column 3 (Column n H)) (out : Column 3 (Column n H) → Prop)
    (root current : Column n (Column 3 H))
    (read : let cut := transverseMask (n := 3) W Y (tagCutMap ξ) cx
            let q := (Z₀.comp G).compLpL 2 volume (energyTransverse W (cut u))
            SliceTransport.inXOrder ((Lx).compLpL 2 volume (cutColumn η q)) = root)
    (hit : current = SliceTransport.inXOrder (maskedReceiver J ξ η (energyValue W v)))
    (columns : ∀ (x : energyGraph 3 W) (q : Column 3 (Column n Q)),
      SliceTransport.inXOrder ((Lx).compLpL 2 volume (cutColumn η q)) = root →
      current = SliceTransport.inXOrder
        ((J.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
          (energyValue W (cutEnergy W η x))) →
      M1FirstTensor W (receiverSeedXField Z₀ B) G U x R (m1StepFlux Z₀ Bk q) →
      out (cutColumn η R - chartError W η x)) :
    FirstLetterTransfer B W Z₀ G Y Bk U ξ η cx u v R out := by
  delta FirstLetterTransfer
  intro cut q
  exact columns (cut v) q read (hit.trans (maskedReceiverCut W J ξ η Y cx v))

private theorem letterCutValue (inj : Function.Injective I) (ξ : Cutoff n) :
    (V).comp (tagCutEnergyMap I inj ξ) = (tagCutMap ξ).comp (V) :=
  ContinuousLinearMap.ext fun z => cutEnergy_value I ξ z

/-- Keep the ordinary source and the negative form flux of the same tensor law.
The lower root supplies the X order of the flux. -/
theorem seedLetterTensor
    (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (P : Gate X) (tight : (J.compLpL 2 (volume : Measure Phys)).comp P.observe = P.observe)
    (C : Q →L[ℝ] Q) (lift : (L).comp (C.compLpL 2 volume) = P.observe.comp L)
    (Bk : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (comm : ∀ᵐ y ∂volume, ∀ v z : Q, inner ℝ (Bk y v) (C z) = inner ℝ (Bk y (C v)) z)
    {D K : ℝ} (norm : ‖Z‖ ≤ Real.sqrt D) (hK : 0 ≤ K) (cap : ∀ᵐ y ∂volume, ‖Bk y‖ ≤ K)
    (Ω : Set (Space n)) (U : Set Phys) (ho : IsOpen U)
    (ξ : Cutoff n) (η : Cutoff 3) (sub : tsupport (⇑η) ⊆ U)
    {f : Column 3 (Column n H)} (s : YSeed I f) (k : Fin 3)
    (R : Column 3 (Column n H)) (w : energyGraph n X)
    (hit : energyValue X w = seedColumn I J ξ η s [k])
    {p : ℕ} {b : List (Fin n) → ℝ}
    (lower : LowerColumn I (P.observe.compLpL 2 volume (seedColumn I J ξ η s [])) b p) :
    FirstLetterTransfer B V N (energyMaskMap (m := n) I inj A J cmp)
      (tagCutEnergyMap I inj ξ) Bk U ξ η (letterCutValue I inj ξ) s.root (s.first k) R (fun G =>
      LetterTensorOnWindow X P Ω w G p (letterFluxCost D K b)) := by
  exact transferOfColumns (n := n) (E := energyGraph n I) I J B V N
    (energyMaskMap (m := n) I inj A J cmp) (tagCutEnergyMap I inj ξ) Bk U ξ η
    (letterCutValue I inj ξ) s.root (s.first k) R
    (fun G => LetterTensorOnWindow X P Ω w G p (letterFluxCost D K b))
    (seedColumn I J ξ η s []) (energyValue X w)
    (letterInputValue I inj A J cmp ξ η s) hit
    (letterTensorOfColumns I J A B T inj cmp sym loc P tight C lift Bk comm norm hK cap
      Ω U ho η sub R w (u := seedColumn I J ξ η s []) (p := p) (b := b) lower)

end ThermalCrystals.Ground.ColdGain
