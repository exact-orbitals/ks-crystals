import ThermalCrystals.Ground.ColdSeedEnergy
import ThermalCrystals.Ground.ColdYPair
import ThermalCrystals.Ground.LiftGraphCut

/-! # Apply the two Y estimates to a single localized root

The X cutoff is a bounded map on the transverse graph. Acting with it on
the root and the first letters preserves their derivative identities,
including in the lower flux. The signed equation uses the derivative of
the entire source of this localized root.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (V : X →L[ℝ] H) (P : X →L[ℝ] Column m F) (R : X →L[ℝ] X)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))

/-- The lower flux differentiates the coefficient on the masked root.
The ordinary source and the differentiated row use the same index. -/
abbrev YFirstAt (C : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)) (Ω : Set Phys)
    (w dw : energyGraph 3 V) (dG : Column 3 H) : Prop :=
  M1FirstTensor V (receiverSeedXField P B) R Ω dw dG
    (m1StepFlux P C ((P.comp R).compLpL 2 volume (energyTransverse V w)))

/-- The first-letter rule is shared by both estimates. It only needs
the evaluation and transverse projections of the X fibre. -/
abbrev YFirstRule (C : Fin 3 → Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)) (Ω : Set Phys) : Prop :=
  ∀ (k : Fin 3) (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
    (∀ i, energyValue V (dw i) = energyGradient V i w) →
    ∀ (G : Column 3 H) (dG : Fin 3 → Column 3 H),
      HasHilbertWeakGradientN G (fun i => dG i) →
      ReceiverTopOnceTensor V (receiverSeedXField P B) R Ω w G →
      YFirstAt V P R B (C k) Ω w (dw k) (dG k)

variable (C : Fin 3 → Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)) (Ω : Set Phys)
    (T : X →L[ℝ] X) (Y : H →L[ℝ] H) (cx : V.comp T = Y.comp V)
    (D : energyGraph 3 V →L[ℝ] Column 3 (Column m F))

/-- Both conclusions use the same first-letter rule, seed and localized
zeroth equation. Work on the outer graph before choosing the X fibre. -/
abbrev OnYRoot
    (goal : energyGraph 3 V → (Fin 3 → energyGraph 3 V) → (Fin 3 → Column 3 H) → Prop) : Prop :=
  let cut := transverseMask (n := 3) V T Y cx
  YFirstRule V P R B C Ω →
  ∀ {u : Column 3 H} (s : FirstRows V D u) (G : Column 3 H) (dG : Fin 3 → Column 3 H),
    HasHilbertWeakGradientN G (fun i => dG i) →
    ReceiverTopOnceTensor V (receiverSeedXField P B) R Ω (cut s.root) G →
    goal s.root s.first dG

/-- Read the derivatives after the X cutoff and use them in the signed law. -/
abbrev YFirstResult (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (dG : Fin 3 → Column 3 H) : Prop :=
  let cut := transverseMask (n := 3) V T Y cx
  (∀ i, energyValue V (cut (dw i)) = energyGradient V i (cut w)) ∧
    ∀ k, YFirstAt V P R B (C k) Ω (cut w) (cut (dw k)) (dG k)

private theorem firstOnRoot :
    OnYRoot V P R B C Ω T Y cx D (YFirstResult V P R B C Ω T Y cx) := by
  intro first u s G dG weak base
  let cut := transverseMask (n := 3) V T Y cx
  have read (i : Fin 3) : energyValue V (cut (s.first i)) = energyGradient V i (cut s.root) :=
    (transverseMask_value V T Y cx (s.first i)).trans
      ((congrArg (Y.compLpL 2 (volume : Measure Phys)) (s.read i)).trans
        (transverseMask_gradient V T Y cx s.root i).symm)
  exact ⟨read, fun k => first k (cut s.root) (fun i => cut (s.first i)) read G dG weak base⟩

private theorem rowsOnRoot (K : H →L[ℝ] H) (cr : V.comp R = K.comp V)
    (η : Cutoff 3) (mask : Column 3 H → Column 3 H)
    (rows : ∀ {u : Column 3 H} (s : FirstRows V D u),
      ReceiverEnergyStep V Y K η T R s.root s.first mask)
    (pair : ∀ (j k : Fin 3) (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
      (∀ i, energyValue V (dw i) = energyGradient V i w) →
      ∀ G : Column 3 H, YFirstAt V P R B (C k) Ω w (dw k) G →
        ∃ z : energyGraph 3 V, energyValue V z =
          cutColumn η (K.compLpL 2 volume (energyGradient V j (dw k)))) :
    OnYRoot V P R B C Ω T Y cx D (fun w dw _ => ReceiverEnergyRows V w dw mask) := by
  intro first u s G dG weak base
  obtain ⟨read, letters⟩ := firstOnRoot V P R B C Ω T Y cx D first s G dG weak base
  let cut := transverseMask (n := 3) V T Y cx
  exact rows s cx cr fun j k =>
    pair j k (cut s.root) (fun i => cut (s.first i)) read (dG k) (letters k)

end

/-- The same first-letter equation drives the next Y gain and the X transpose. -/
theorem yFirstOfRoot (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (C : Fin 3 → Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    {Ω : Set Phys} (χ : Cutoff m) :
    let V := energyValue (n := m) I
    let P := energyTransverse (n := m) I
    let R := energyMaskMap (m := m) I inj A J cmp
    let X := tagCutEnergyMap I inj χ
    let Y := tagCutMap (H := H) χ
    let cx : V.comp X = Y.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I χ z
    OnYRoot V P R B C Ω X Y cx (formColumn I) (YFirstResult V P R B C Ω X Y cx) := by
  intro V P R X Y cx
  exact firstOnRoot V P R B C Ω X Y cx (formColumn I)

/-- The only equation on the seed is the zeroth tensor law.
The two implications for general graph vectors depend on the coefficient
and the gate. They need no higher derivatives of this seed. -/
theorem yRowsOfRoot (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (C : Fin 3 → Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    {Ω : Set Phys} (ho : IsOpen Ω) (χ : Cutoff m) (ξ η : Cutoff 3) {O : Set Phys}
    (hO : IsOpen O) (inside : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, ξ y = 1)
    (step : ∀ j k, M1SeedAt (m := m) I inj A J cmp B (C k) Ω ξ j k) :
    let V := energyValue (n := m) I
    let P := energyTransverse (n := m) I
    let R := energyMaskMap (m := m) I inj A J cmp
    let X := tagCutEnergyMap I inj χ
    let Y := tagCutMap (H := H) χ
    let cx : V.comp X = Y.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I χ z
    OnYRoot V P R B C Ω X Y cx (formColumn I)
      (fun w dw _ => ReceiverEnergyRows V w dw (maskedReceiver J χ η)) := by
  intro V P R X Y cx
  let K := J.compLpL 2 (volume : Measure (Space m))
  have cr : V.comp R = K.comp V :=
    ContinuousLinearMap.ext fun z => transverseMask_value I A J cmp z
  exact rowsOnRoot V P R B C Ω X Y cx (formColumn I) K cr η (maskedReceiver J χ η)
    (fun s => yEnergyRows I J χ η s X R)
    (fun j k => pairOfSigned I inj A J cmp sym B (C k) ho ξ η hO inside flat j k (step j k))

end ThermalCrystals.Ground.ColdGain
