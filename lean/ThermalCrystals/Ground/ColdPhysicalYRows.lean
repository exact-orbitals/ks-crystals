import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepPhysical
import ThermalCrystals.Ground.ColdPhysicalMask
import ThermalCrystals.Ground.ColdYRoot
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Base

/-! # Qualitative Y energy for the physical mask

A single root equation on Ω and its first source derivative suffice for
every word of length at most two. The coefficient estimates use ξ inside
the physical ball and the result is read at η inside the plateau of ξ.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity PhysicalBoundary GateKinetic GroundCell
attribute [local instance] GraphTransport.graphInner physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn g X Y σ C}
local notation "S" => Λ.supercell l hl

/-- Identify the smooth mask with the column multiplier before restricting
scalars and forming the gate on the energy graph. -/
private theorem smoothRowMask (δ : ℝ) :
    twoHoleSmoothMask S n X Y (maskCellRadius l δ) =
      twoHoleColumnMult S (twoHoleSmoothRep n X Y (maskCellRadius l δ)) :=
  ContinuousLinearMap.ext fun v => (twoHoleColumnMult_smoothRep S n X Y (maskCellRadius l δ) v).symm

/-- The localized base equation, stated once over an abstract X fibre. -/
private abbrev PhysicalYBase {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) (⊤ : ENNReal) (volume : Measure Phys))
    (R : F →L[ℝ] F) (Ω : Set Phys) (T : F →L[ℝ] F) (U : H →L[ℝ] H)
    (cx : V.comp T = U.comp V) (w : energyGraph 3 V) (G : Column 3 H) : Prop :=
  ReceiverTopOnceTensor V B R Ω (transverseMask (n := 3) V T U cx w) G

set_option synthInstance.maxHeartbeats 135000 in
set_option maxHeartbeats 530000 in
/-- The first signed law has exactly the derivative of the localized
ordinary source and the form commutator of the masked root. -/
theorem physicalFirstOfRoot {m : ℕ}
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    (δ : ℝ) {Ω : Set Phys} (dom : Ω ⊆ ball (0 : Phys) a) (χ : Cutoff m) :
    let I := Q.evaluation.restrictScalars ℝ
    let inj := physicalEvaluation_injective Q
    let J := (twoHoleSmoothMask S n X Y (maskCellRadius l δ)).restrictScalars ℝ
    ∀ (A : Q.Carrier →L[ℝ] Q.Carrier) (cmp : I.comp A = J.comp I),
    letI : InnerProductSpace ℝ (energyGraph m I) := GraphTransport.graphInner m I
    letI : CompleteSpace (energyGraph m I) := energyGraph_complete m I
    let V : energyGraph m I →L[ℝ] Column m (ColumnSpace' S n) := energyValue (n := m) I
    let P := energyTransverse (n := m) I
    let R := energyMaskMap (m := m) I inj A J cmp
    let T := tagCutEnergyMap I inj χ
    let U := tagCutMap (H := ColumnSpace' S n) χ
    let cx : V.comp T = U.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I χ z
    let B := receiverSeedXField (n := 3) P (F.lp 0 Fin.elim0)
    let cut := transverseMask (n := 3) V T U cx
    ∀ {u : Column 3 (Column m (ColumnSpace' S n))} (s : YSeed I u)
      (G : Column 3 (Column m (ColumnSpace' S n))) (dG : Fin 3 → Column 3 (Column m (ColumnSpace' S n))),
      HasHilbertWeakGradientN G (fun i => dG i) →
      PhysicalYBase (F := energyGraph m I) (H := Column m (ColumnSpace' S n)) V B R Ω T U cx s.root G →
      ∀ k : Fin 3, YFirstAt V P R (F.lp 0 Fin.elim0) (F.lp 1 (Fin.cons (yAxis k) Fin.elim0)) Ω
        (cut s.root) (cut (s.first k)) (dG k) := by
  intro I inj
  simp only [smoothRowMask (Λ := Λ) (hl := hl) δ]
  intro A cmp u s G dG weak base
  let b := twoHoleSmoothRep n X Y (maskCellRadius l δ)
  let J := (twoHoleColumnMult S b).restrictScalars ℝ
  let C₁ := fun k : Fin 3 => F.lp 1 (Fin.cons (yAxis k) Fin.elim0)
  exact (yFirstOfRoot I inj A J cmp (F.lp 0 Fin.elim0) C₁ χ
    (fun k => F.m1_first_tensor_on ha dom m k (b := b) A cmp) s G dG weak base).2

set_option synthInstance.maxHeartbeats 135000 in
set_option maxHeartbeats 530000 in
/-- The mask acts on the given form space by the same lift A used to
test the root law. There is no estimate on A in the hypotheses. -/
theorem physicalYRows {m : ℕ}
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a) (hD : 1 ≤ D) (hK : ∀ d, 0 ≤ K d)
    (δ : ℝ) {Ω : Set Phys} (ho : IsOpen Ω) (dom : Ω ⊆ ball (0 : Phys) a)
    (χ : Cutoff m) (ξ η : Cutoff 3) (sub : tsupport (⇑ξ) ⊆ Ω)
    {O : Set Phys} (hO : IsOpen O) (inside : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, ξ y = 1) :
    let I := Q.evaluation.restrictScalars ℝ
    let inj := physicalEvaluation_injective Q
    let J := (twoHoleSmoothMask S n X Y (maskCellRadius l δ)).restrictScalars ℝ
    ∀ (A : Q.Carrier →L[ℝ] Q.Carrier) (cmp : I.comp A = J.comp I),
    letI : InnerProductSpace ℝ (energyGraph m I) := GraphTransport.graphInner m I
    letI : CompleteSpace (energyGraph m I) := energyGraph_complete m I
    let V : energyGraph m I →L[ℝ] Column m (ColumnSpace' S n) := energyValue (n := m) I
    let P := energyTransverse (n := m) I
    let R := energyMaskMap (m := m) I inj A J cmp
    let T := tagCutEnergyMap I inj χ
    let U := tagCutMap (H := ColumnSpace' S n) χ
    let cx : V.comp T = U.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I χ z
    ∀ {u : Column 3 (Column m (ColumnSpace' S n))} (s : YSeed I u)
      (G : Column 3 (Column m (ColumnSpace' S n))) (dG : Fin 3 → Column 3 (Column m (ColumnSpace' S n))),
      HasHilbertWeakGradientN G (fun i => dG i) →
      PhysicalYBase (F := energyGraph m I) (H := Column m (ColumnSpace' S n))
        V (receiverSeedXField (n := 3) P (F.lp 0 Fin.elim0)) R Ω T U cx s.root G →
      YEnergyRows I J χ η s := by
  intro I inj
  have hs := cellMask_complex_symmetric S n X Y (maskCellRadius l δ)
  simp only [smoothRowMask (Λ := Λ) (hl := hl) δ] at hs ⊢
  intro A cmp u s G dG weak base
  let b := twoHoleSmoothRep n X Y (maskCellRadius l δ)
  let J := (twoHoleColumnMult S b).restrictScalars ℝ
  have sym : J.toLinearMap.IsSymmetric := ScalarTransport.symmetric (A := twoHoleColumnMult S b) hs
  let C₁ := fun k : Fin 3 => F.lp 1 (Fin.cons (yAxis k) Fin.elim0)
  have step := fun j k : Fin 3 => F.m1_empty_x_graph_on ha hD hK
    (twoHoleSmoothFirstDerivatives S n X Y (maskCellRadius l δ))
    (twoHoleSmoothRep_perm n X Y (maskCellRadius l δ)) dom m ξ sub j k A cmp
  exact yRowsOfRoot I inj A J cmp sym (F.lp 0 Fin.elim0) C₁ ho χ ξ η hO inside flat step
    (fun k => F.m1_first_tensor_on ha dom m k (b := b) A cmp) s G dG weak base

end ThermalCrystals.Ground.ColdGain
