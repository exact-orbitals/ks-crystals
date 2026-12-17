import ThermalCrystals.Ground.ColdPairRoot
import ThermalCrystals.Ground.LiftScalarTransport
import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.ColdPairTest
import ThermalCrystals.Ground.ColdXProbe
import ThermalCrystals.Ground.LiftSignedTensor
import ThermalCrystals.Ground.LiftProbeGate
import ThermalCrystals.Ground.GenericTwoTagExteriorGate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedMatrix
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedKinetic

/-! # Test an ordered pair with a scalar X observation

The test on the physical root is differentiated twice in Y. The pair
itself is required in the graph only after the Y cutoff. The projected
form rows before that cutoff may still carry the larger padding.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary GroundCell GateKinetic LiftRegularity
attribute [local instance] GraphTransport.graphInner

section

variable {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem probeChartGate (I : Q →L[ℝ] H)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (act : I.comp C = P.comp I)
    (η : Cutoff 3) (p : energyGraph 3 I) :
    m1ChartTest I η (transverseMask I C P act p) =
      P.compLpL 2 volume (m1ChartTest I η p) := by
  simp only [m1ChartTest, sum_apply, add_apply, smul_apply, comp_apply,
    transverseMask_value, transverseMask_gradient, map_sum, map_add, map_smul,
    tagCutMap_apply, cutColumn_compLp]

omit [CompleteSpace Q] in
theorem probeChartPad (I : Q →L[ℝ] H) (padY η : Cutoff 3)
    (flat : ∀ y ∈ tsupport (⇑η), padY y = 1) (p : energyGraph 3 I) (h : Column 3 H) :
    inner ℝ (cutColumn padY h) (m1ChartTest I η p) =
      inner ℝ h (m1ChartTest I η p) := by
  have keep (χ : Cutoff 3) (sub : tsupport (⇑χ) ⊆ tsupport (⇑η)) (v : Column 3 H) :
      cutColumn padY (cutColumn χ v) = cutColumn χ v := by
    apply ext_inner_left ℝ
    intro z
    rw [← cutColumn_symmetric padY, ← cutColumn_symmetric χ,
      cutColumn_plateau χ padY (fun y hy => flat y (sub hy)), cutColumn_symmetric]
  have sub (i : Fin 3) (χ : Cutoff 3) : tsupport (⇑(cutDeriv i χ)) ⊆ tsupport (⇑χ) :=
    tsupport_fderiv_apply_subset ℝ (yAxis i)
  have hit : tagCutMap padY (m1ChartTest I η p) = m1ChartTest I η p := by
    simp only [m1ChartTest, sum_apply, add_apply, smul_apply, comp_apply, map_sum, map_add,
      map_smul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [tagCutMap_apply, keep _ (sub i η), keep _ ((sub i (cutDeriv i η)).trans (sub i η))]
  rw [cutColumn_symmetric]
  exact congrArg (inner ℝ h) hit

/-- Move one gate from the double test to the padded value. The transverse
part retains that gate on the test in the form space. -/
private theorem maskedPairTest (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (cmp : I.comp C = P.comp I)
    (sym : P.toLinearMap.IsSymmetric) (padY η : Cutoff 3)
    (flat : ∀ y ∈ tsupport (⇑η), padY y = 1) (u : Column 3 Q) (h : Column 3 H)
    (value : cutColumn padY h = P.compLpL 2 volume (I.compLpL 2 volume u))
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    let t := yGraphTest I ψ hs hc (C θ)
    let q := energyTransverse I t
    inner ℝ (I.compLpL 2 volume u) (m1ChartTest I η (yGraphTest I ψ hs hc (C (C θ)))) =
      inner ℝ h (m1ChartTest I η t) ∧
    energyTransverse I (yGraphTest I ψ hs hc (C (C θ))) = C.compLpL 2 volume q := by
  intro t q
  rw [← probeGateTest I inj C P cmp hs hc (C θ)]
  refine ⟨?_, transverseMask_transverse I C P cmp t⟩
  rw [probeChartGate, ← symmetric_column_pair P sym, ← value]
  exact probeChartPad I padY η flat t h

private theorem rootKinetic (I : Q →L[ℝ] H) (q : energyGraph 3 I)
    {τ : Phys → ℝ} (hs : ContDiff ℝ ∞ τ) (hc : HasCompactSupport τ)
    (z : Q) (i : Fin 3) :
    inner ℝ (energyGradient I i q) (energyGradient I i (yGraphTest I τ hs hc z)) =
      -inner ℝ (I (yProbe (yTestDerivative i (yTestDerivative i τ))
        (energyTransverse I q))) (I z) := by
  have d := yTestDerivative_smooth i hs
  have c : HasCompactSupport (yTestDerivative i τ) := hc.fderiv_apply ℝ (yAxis i)
  have dg : energyGradient I i (yGraphTest I τ hs hc z) =
      (scalarTest _ d c).adjoint (I z) :=
    tensorGradient I τ hs hc i z
  have m : MemLp (yTestDerivative i (yTestDerivative i τ)) 2 volume :=
    (yTestDerivative_smooth i d).continuous.memLp_of_hasCompactSupport
      (c.fderiv_apply ℝ (yAxis i))
  have move := ColumnTransport.probe_map I m (energyTransverse I q)
  rw [probe_apply, probe_apply] at move
  have e : I (yProbe (yTestDerivative i (yTestDerivative i τ)) (energyTransverse I q)) =
      -yProbe (yTestDerivative i τ) (energyGradient I i q) :=
    move.symm.trans (yProbe_first (energyValue_gradient I q) _ d c i)
  rw [dg, adjoint_inner_right, scalarTest, probe_apply, e, inner_neg_left, neg_neg]
  rfl

private theorem rootProbeAsForm (I : Q →L[ℝ] H)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (B₀ : Phys → Q →L[ℝ] Q)
    (ae : ⇑B =ᵐ[volume] B₀) (r : energyGraph 3 I)
    {u : Column 3 Q} (base : energyTransverse I r = u)
    {τ : Phys → ℝ} (hs : ContDiff ℝ ∞ τ) (hc : HasCompactSupport τ) (z : Q) :
    secondTagVaryingPair I B r (yGraphTest I τ hs hc z) =
      (∫ y, τ y * inner ℝ (B₀ y (u y)) z) +
      -(1/2 : ℝ) * ∑ i, inner ℝ (I (yProbe (yTestDerivative i (yTestDerivative i τ))
        u)) (I z) := by
  subst u
  unfold secondTagVaryingPair
  simp only [rootKinetic I r hs hc z, Finset.sum_neg_distrib, mul_neg, neg_mul]
  congr 1
  have mz : MemLp (fun y => τ y • z) 2 volume :=
    (hs.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae, secondTagFormAction_ae B (energyTransverse I r), jetColumn_ae mz]
    with y a f t
  change energyTransverse I (yGraphTest I τ hs hc z) y = τ y • z at t
  rw [f, a, t, real_inner_smul_right]

/-- Subtract the three positive-order form terms only after combining the
root and kinetic identities. The two first derivatives may coincide. -/
private theorem pairBalance {root external kinetic leading main drift before chart a b c : ℝ}
    (raw : root = external + kinetic) (form : external = a + b + c + main)
    (kin : drift = kinetic + before) (move : before = chart) (test : leading = main) :
    leading + drift = root + chart - a - b - c := by
  rw [raw, form, kin, move, test]
  abel

end

attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ c a D : ℝ} {K : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green X Y σ c}
local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S n
local notation "I" => Q.evaluation.restrictScalars ℝ
local notation "Word" => List (Fin 3)

/-- The principal part on the masked pair reduces to the form and
Y kinetic energy of the root against ∂ₖ∂ⱼ(ηψ). The lower terms enter
with one count lift on the column and one on the test. -/
theorem pairProbePrincipal
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a) (j k : Fin 3)
    (padY η : Cutoff 3) (inside : tsupport (⇑η) ⊆ ball (0 : Phys) a)
    {O : Set Phys} (sub : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, padY y = 1)
    (u : Word → Column 3 Q.Carrier) (g : Word → Fin 3 → Column 3 Q.Carrier)
    (step : ∀ v : Word, v = [] ∨ v = [k] →
      HasHilbertWeakGradientN (u v) (fun i => g v i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ O → g v i y = u (i::v) y)
    {b : Rep n} (C : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (C z) = twoHoleColumnMult S b (Q.evaluation z))
    (root : energyGraph 3 I) (base : energyTransverse I root = u [])
    (p : energyGraph 3 I) (read : energyTransverse I p = cutColumn η (u [j,k]))
    (h : Column 3 H)
    (value : cutColumn padY h = ((twoHoleColumnMult S b).restrictScalars ℝ).compLpL 2 volume
      ((I).compLpL 2 volume (u [j,k])))
    (probeY : PairTest η j k) (θ : Q.Carrier) :
    let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    let W := fun v => C.compLpL 2 volume (cutColumn η (u v))
    let t := yGraphTest I probeY.ψ probeY.smooth probeY.compact (C θ)
    let q := energyTransverse I t
    secondTagVaryingPair I (F.lp 0 Fin.elim0) p (yGraphTest I probeY.ψ probeY.smooth probeY.compact (C (C θ))) =
      secondTagVaryingPair I (F.lp 0 Fin.elim0) root (yGraphTest I probeY.τ probeY.smooth₂ probeY.compact₂ (C (C θ))) +
      inner ℝ h (m1ChartTest I η t) -
      inner ℝ (secondTagFormAction B₂ (W [])) q -
      inner ℝ (secondTagFormAction (B₁ k) (W [j])) q -
      inner ℝ (secondTagFormAction (B₁ j) (W [k])) q := by
  intro B₁ B₂ W t q
  let P := (twoHoleColumnMult S b).restrictScalars ℝ
  have cmp : (I).comp C = P.comp I := ContinuousLinearMap.ext act
  have inj := physicalEvaluation_injective Q
  have sym : P.toLinearMap.IsSymmetric :=
    ScalarTransport.symmetric (A := twoHoleColumnMult S b)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleColumnMult S b))
  have kin := m1_seed_y_kinetic I inj j k η sub u g step p read probeY.smooth probeY.compact (C (C θ))
  have form := F.m1_seed_form_pair ha j k η inside sub u g step C act probeY.smooth probeY.compact θ
  have shift := maskedPairTest I inj C P cmp sym padY η (fun y hy => flat y (sub hy))
    (u [j,k]) h value probeY.smooth probeY.compact θ
  have test := congrArg₂ (fun x y => inner ℝ (secondTagFormAction (F.lp 0 Fin.elim0) x) y)
    read shift.2
  have raw := rootProbeAsForm I (F.lp 0 Fin.elim0) (F.op 0 Fin.elim0)
    (F.lp_ae 0 Fin.elim0) root base probeY.smooth₂ probeY.compact₂ (C (C θ))
  exact pairBalance raw form kin shift.1 test

end ThermalCrystals.Ground.ColdGain
