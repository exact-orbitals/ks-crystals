import ThermalCrystals.Ground.ColdPairXProbe
import ThermalCrystals.Ground.ColdPairProductLaw
import ThermalCrystals.Ground.LiftModeProduct

/-! # Test the ordered pair on the varying chart

Move both Y derivatives to the test on the padded root. The ordinary
equation and the principal form then share one scalar response. Only
the three lower form rows are needed from the norm estimate.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary GroundCell GateKinetic LiftRegularity
attribute [local instance] GraphTransport.graphInner physicalFluxCarrierReal physicalFluxColumnReal

/-- Fix the submodule norm before specializing the physical graph. -/
private abbrev pairGraphSpace {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (I : E →L[ℝ] H) :
    NormedSpace ℝ (energyGraph 3 I) := inferInstance

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n m : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ c a D : ℝ} {K : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green X Y σ c}
local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S n
local notation "I" => Q.evaluation.restrictScalars ℝ
local instance pairPhysicalSpace : NormedSpace ℝ (energyGraph 3 I) := pairGraphSpace I

/-- Derive the ordered tensor from the zero-flux root equation. The first
letter and second letter may coincide. Both contributions are retained. -/
theorem pairProduct
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    (chart : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I (F.lp 0 Fin.elim0)))
    (J : H →L[ℝ] H) (J' : Q.Carrier →L[ℝ] Q.Carrier) (smooth : (I).comp J' = J.comp I)
    (A : chart.Carrier →L[ℝ] chart.Carrier)
    {b : Rep n} (C : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (C z) = twoHoleColumnMult S b (Q.evaluation z))
    (ξ : Cutoff m) (padY η : Cutoff 3) (κ ζ offset : ℝ) (hm : 2 < m)
    (Rₓ : energyGraph m I →L[ℝ] Column m H)
    (law : ∀ v : energyGraph m I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    (j k : Fin 3)
    {Ω : Set (Space m)} {O : Set Phys} (ho : IsOpen Ω) (flatX : ∀ x ∈ Ω, ξ x = 1)
    (hO : IsOpen O) (flatY : ∀ y ∈ O, padY y = 1)
    (sub : tsupport (⇑η) ⊆ O) (inside : tsupport (⇑η) ⊆ ball (0 : Phys) a) :
    let P := (twoHoleColumnMult S b).restrictScalars ℝ
    let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    ModeTensorOnWindow I B₂ (B₁ k) (B₁ j) chart.toGraph J A C P ξ padY η κ ζ offset Rₓ j k Ω := by
  intro P B₁ B₂ q s
  have inj := physicalEvaluation_injective Q
  have gate : (I).comp C = P.comp I := ContinuousLinearMap.ext act
  have sym : P.toLinearMap.IsSymmetric :=
    ScalarTransport.symmetric (A := twoHoleColumnMult S b)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleColumnMult S b))
  exact pairProductOfPrincipal (m := m) I inj
    (F.lp 0 Fin.elim0) B₂ (B₁ k) (B₁ j) chart.toGraph chart.represents
    J J' smooth A C P gate sym
    ξ padY η κ ζ offset hm Rₓ law j k ho flatX hO flatY sub
    (fun f g step => pairProbePrincipal F ha j k padY η inside sub flatY f g step C act) s

end ThermalCrystals.Ground.ColdGain
