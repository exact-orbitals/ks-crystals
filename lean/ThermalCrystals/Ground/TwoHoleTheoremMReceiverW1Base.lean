import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseProbe

/-! # Obtain the signed first receiver equation from the zeroth equation -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

private def receiverBaseFineRows {A B : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [CompleteSpace B] (V : A →L[ℝ] B)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V) : Prop :=
  ∀ i, energyValue (n := 3) V (dw i) = energyGradient (n := 3) V i w
local instance receiverBaseGraphInner {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (n : ℕ) (I : A →L[ℝ] B) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)


variable {m : ℕ} {X H Q : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

set_option maxHeartbeats 950000 in
/-- Ordinary forcing is differentiated only once. Its derivative is
that of the entire already gated right side, including the radial
product. The separately signed form term comes from the left side. -/
theorem m1_first_tensor_from_base (V : X →L[ℝ] H) (inj : Function.Injective V)
    (P : X →L[ℝ] Column m Q) (A : Q →L[ℝ] Q) (R : X →L[ℝ] X)
    (proj : P.comp R = (A.compLpL 2 volume).comp P)
    (B C : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (b : Phys → Q →L[ℝ] Q) (db : Fin 3 → Phys → Q →L[ℝ] Q)
    (Ω : Set Phys) (cb : Continuous b) (cd : ∀ i, Continuous (db i))
    (sym : ∀ y, (b y).toLinearMap.IsSymmetric) (dsym : ∀ i y, (db i y).toLinearMap.IsSymmetric)
    (der : ∀ i y, y ∈ Ω → HasLineDerivAt ℝ b (db i y) y (yAxis i))
    (k : Fin 3) (rep : ⇑B =ᵐ[volume] b) (dc : ⇑C =ᵐ[volume] db k)
    (pair : ∀ᵐ y ∂volume, ∀ u v, inner ℝ (C y u) (A v) = inner ℝ (C y (A u)) v)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (read : ∀ i, energyValue V (dw i) = energyGradient V i w)
    (G : Column 3 H) (dG : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN G (fun i => dG i))
    (base : ReceiverTopOnceTensor V (receiverSeedXField P B) R Ω w G) :
    M1FirstTensor V (receiverSeedXField P B) R Ω (dw k) (dG k)
      (m1StepFlux P C ((P.comp R).compLpL 2 volume (energyTransverse V w))) := by
  intro φ hs hc sub v z
  obtain ⟨hQ,hK⟩ := physical_derivative_rows V inj w dw read
  have test := base (yTestDerivative k φ) (yTestDerivative_smooth k hs) (hc.fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _).trans sub) v
  let W := secondTagFormAction (receiverSeedXField P B)
  let S := m1StepFlux P C ((P.comp R).compLpL 2 volume (energyTransverse V w))
  have form := m1_form_derivative_probe P A R proj B C b db Ω cb cd sym dsym der k
    rep dc pair (energyTransverse V w) (fun i => energyTransverse V (dw i)) hQ φ hs hc sub (R v)
  change inner ℝ (yProbe (yTestDerivative k φ) (W (energyTransverse V w))) z =
    -(inner ℝ (yProbe φ (W (energyTransverse V (dw k)))) z +
      inner ℝ (yProbe φ S) (R v)) at form
  have grad (i : Fin 3) :
      yProbe (yTestDerivative i (yTestDerivative k φ)) (energyGradient V i w) =
        -yProbe (yTestDerivative i φ) (energyGradient V i (dw k)) := by
    rw [yTestDerivative_comm i k hs]
    exact yProbe_first (hK i) _ (yTestDerivative_smooth i hs) (hc.fderiv_apply ℝ _) k
  change inner ℝ (yProbe (yTestDerivative k φ) (W (energyTransverse V w))) z +
    (1/2 : ℝ) * (∑ i, inner ℝ (yProbe (yTestDerivative i (yTestDerivative k φ))
      (energyGradient V i w)) (V z)) =
    inner ℝ (yProbe (yTestDerivative k φ) G) (V (R v)) at test
  rw [form, yProbe_first weak φ hs hc k] at test
  simp only [grad, inner_neg_left, Finset.sum_neg_distrib] at test
  change inner ℝ (yProbe φ (W (energyTransverse V (dw k)))) z +
    (1/2 : ℝ) * (∑ i, inner ℝ (yProbe (yTestDerivative i φ)
      (energyGradient V i (dw k))) (V z)) =
    inner ℝ (yProbe φ (dG k)) (V (R v)) - inner ℝ (yProbe φ S) (R v)
  linarith only [test]

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ}
    {Q : Γ.NormingExteriorForm hn g X Y σ C}
local notation "S" => Λ.supercell l hl

private def receiverBaseClaim {X H T : Type*} {m : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    (V : X →L[ℝ] H) (P : X →L[ℝ] Column m T)
    (B C : Lp (T →L[ℝ] T) ∞ (volume : Measure Phys))
    (R : X →L[ℝ] X) (Ω : Set Phys) (k : Fin 3) : Prop :=
  ∀ (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
    receiverBaseFineRows V w dw →
  ∀ (G : Column 3 H) (dG : Fin 3 → Column 3 H),
    HasHilbertWeakGradientN G (fun i => dG i) →
    ReceiverTopOnceTensor V (receiverSeedXField P B) R Ω w G →
    M1FirstTensor V (receiverSeedXField P B) R Ω (dw k) (dG k)
      (m1StepFlux P C ((P.comp R).compLpL 2 volume (energyTransverse (n := 3) V w)))

private theorem receiverBasePhysicalCore {E₀ H₀ : Type*} {m : ℕ}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    {Ω : Set Phys} (dom : Ω ⊆ ball (0 : Phys) a)
    {b : Rep n} (V : E₀ →L[ℝ] H₀) (inj : Function.Injective V)
    (P : E₀ →L[ℝ] Column m Q.Carrier) (A : Q.Carrier →L[ℝ] Q.Carrier)
    (R : E₀ →L[ℝ] E₀) (proj : P.comp R = (A.compLpL 2 volume).comp P)
    (acts : ∀ v, ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' S n]
      fun p => (b p.2.2.2 : ℂ) * Q.evaluation v p)
    (k : Fin 3) : receiverBaseClaim V P (F.lp 0 Fin.elim0)
      (F.lp 1 (Fin.cons (yAxis k) Fin.elim0)) R Ω k := by
  intro w dw read G dG weak base
  let d : Fin 3 → Fin 1 → Phys := fun i => Fin.cons (yAxis i) Fin.elim0
  let b₀ : Phys → Q.Carrier →L[ℝ] Q.Carrier := F.op 0 Fin.elim0
  let b₁ : Fin 3 → Phys → Q.Carrier →L[ℝ] Q.Carrier := fun i => F.op 1 (d i)
  let B₀ : Lp (Q.Carrier →L[ℝ] Q.Carrier) ∞ (volume : Measure Phys) := F.lp 0 Fin.elim0
  let B₁ : Lp (Q.Carrier →L[ℝ] Q.Carrier) ∞ (volume : Measure Phys) := F.lp 1 (d k)
  have cb : Continuous b₀ := F.continuous 0 Fin.elim0
  have cd (i : Fin 3) : Continuous (b₁ i) := F.continuous 1 (d i)
  have sy (y : Phys) : (b₀ y).toLinearMap.IsSymmetric := F.symmetric ha 0 Fin.elim0 y
  have ds (i : Fin 3) (y : Phys) : (b₁ i y).toLinearMap.IsSymmetric :=
    F.symmetric ha 1 (d i) y
  have der (i : Fin 3) (y : Phys) (h : y ∈ Ω) :
      HasLineDerivAt ℝ b₀ (b₁ i y) y (yAxis i) := F.operator_line 0 Fin.elim0 (yAxis i) (dom h)
  have ae₀ : ⇑B₀ =ᵐ[volume] b₀ := F.lp_ae 0 Fin.elim0
  have ae₁ : ⇑B₁ =ᵐ[volume] b₁ k := F.lp_ae 1 (d k)
  have pair : ∀ᵐ y ∂volume, ∀ u v : Q.Carrier,
      inner ℝ (B₁ y u) (A v) = inner ℝ (B₁ y (A u)) v :=
    F.lp_mask ha 1 Nat.one_pos (d k) (fun p => b p.2.2.2) A acts
  exact m1_first_tensor_from_base V inj P A R proj B₀ B₁ b₀ b₁ Ω cb cd sy ds der k
    ae₀ ae₁ pair w dw read G dG weak base

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1300000 in
/-- Differentiating a compactly supported test keeps it in the same
region Ω. The operator derivative is only needed on that region. -/
theorem PhysicalSecondTagFields.m1_first_tensor_on
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    {Ω : Set Phys} (dom : Ω ⊆ ball (0 : Phys) a) (m : ℕ) (k : Fin 3)
    {b : Rep n} (A : Q.Carrier →L[ℝ] Q.Carrier) :
    let I := Q.evaluation.restrictScalars ℝ
    let J := (twoHoleColumnMult S b).restrictScalars ℝ
    ∀ cmp : I.comp A = J.comp I,
    letI : InnerProductSpace ℝ (energyGraph m I) := receiverBaseGraphInner m I
    letI : InnerProductSpace ℝ (Column m (ColumnSpace' S n)) :=
      MeasureTheory.L2.innerProductSpace (𝕜 := ℝ)
    let V : energyGraph m I →L[ℝ] Column m (ColumnSpace' S n) := energyValue (n := m) I
    let P := energyTransverse (n := m) I
    let R := energyMaskMap (m := m) I (physicalEvaluation_injective Q) A J cmp
    receiverBaseClaim V P (F.lp 0 Fin.elim0) (F.lp 1 (Fin.cons (yAxis k) Fin.elim0)) R Ω k := by
  intro I J cmp V P R
  have proj : P.comp R = (A.compLpL 2 volume).comp P :=
    ContinuousLinearMap.ext fun z => transverseMask_transverse I A J cmp z
  have act v : Q.evaluation (A v) = twoHoleColumnMult S b (Q.evaluation v) :=
    DFunLike.congr_fun cmp v
  have acts v : ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' S n]
      fun p => (b p.2.2.2 : ℂ) * Q.evaluation v p := by
    rw [act]
    exact twoHoleColumnMult_ae ..
  have inj : Function.Injective V := energyValue_injective (m := m) I (physicalEvaluation_injective Q)
  have provided := receiverBasePhysicalCore (E₀ := ↥(energyGraph m I)) (H₀ := Column m (ColumnSpace' S n))
    (m := m) F ha dom (b := b) V inj P A R proj acts k
  exact provided

end ThermalCrystals.Ground.GroundCell
