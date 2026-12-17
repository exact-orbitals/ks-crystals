import ThermalCrystals.Ground.PhysicalSecondTagSourceHardy
import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.ColdColumnProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField

/-! # Compact X observations on the receiver graph

The adjoint of a scalar observation inserts a scalar tensor. Its graph
analogue inserts exactly the same tensor, including the kinetic rows.
This allows arbitrary receiver tests without a second density argument.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section

variable {n : ℕ} (I : Q →L[ℝ] H) (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
include hs hc

theorem xProbeAdjoint (h : H) :
    (scalarTest φ hs hc).adjoint h = jetColumn (fun x => φ x • h) := by
  apply ext_inner_left ℝ
  intro u
  have hi := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hs.continuous hc
  have mem : MemLp (fun x => φ x • h) 2 volume :=
    (hs.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  rw [adjoint_inner_right, scalarTest, probe_apply, L2.inner_def]
  change (innerSLFlip ℝ h) (∫ x, φ x • u x) = _
  rw [← (innerSLFlip ℝ h).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae mem] with x e
  rw [e]
  change inner ℝ (φ x • u x) h = inner ℝ (u x) (φ x • h)
  rw [real_inner_smul_left, real_inner_smul_right]

def xProbeForm : energyGraph n I →L[ℝ] Q :=
  (scalarTest φ hs hc).comp (energyTransverse I)

def xProbeKinetic : energyGraph n I →L[ℝ] H :=
  ∑ i : Fin n, (derivativeTest φ hs hc (EuclideanSpace.single i (1 : ℝ))).comp (energyGradient I i)

def xInsert : Q →L[ℝ] energyGraph n I :=
  (xProbeForm I φ hs hc + (1/2 : ℝ) • I.adjoint.comp (xProbeKinetic I φ hs hc)).adjoint

theorem xProbeFormValue :
    I.comp (xProbeForm I φ hs hc) = (scalarTest φ hs hc).comp (energyValue I) := by
  apply ContinuousLinearMap.ext
  intro u
  exact (ColumnTransport.probe_map I (hs.continuous.memLp_of_hasCompactSupport hc)
    (energyTransverse I u)).symm

theorem tensorGradient (i : Fin n) (θ : Q) :
    energyGradient I i (yGraphTest I φ hs hc θ) =
      (derivativeTest φ hs hc (EuclideanSpace.single i (1 : ℝ))).adjoint (I θ) := by
  let ψ := cutDeriv i (⟨φ, hs, hc, fun _ _ => trivial⟩ : Cutoff n)
  change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • jetColumn (fun x => ψ x • I θ)) = _
  rw [smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]
  exact (xProbeAdjoint ψ ψ.contDiff ψ.hasCompactSupport (I θ)).symm

theorem xInsert_eq (θ : Q) :
    xInsert I φ hs hc θ = yGraphTest I φ hs hc θ := by
  apply ext_inner_left ℝ
  intro u
  have ht : energyTransverse I (yGraphTest I φ hs hc θ) =
      (scalarTest φ hs hc).adjoint θ := (xProbeAdjoint φ hs hc θ).symm
  rw [xInsert, adjoint_inner_right, energy_inner, ht, adjoint_inner_right]
  simp only [xProbeForm, xProbeKinetic, add_apply, smul_apply, comp_apply, sum_apply,
    inner_add_left, real_inner_smul_left, adjoint_inner_left, sum_inner,
    tensorGradient I φ hs hc, adjoint_inner_right]

theorem xInsertValue :
    (energyValue I).comp (xInsert I φ hs hc) = (scalarTest φ hs hc).adjoint.comp I := by
  apply ContinuousLinearMap.ext
  intro θ
  rw [comp_apply, comp_apply, xInsert_eq]
  apply ext_inner_left ℝ
  intro u
  change inner ℝ u (I.compLpL 2 volume (jetColumn (fun x => φ x • θ))) = _
  rw [← xProbeAdjoint φ hs hc θ, fiber_adjoint_pair, adjoint_inner_right, adjoint_inner_right]
  simp only [scalarTest, ColumnTransport.probe_map, adjoint_inner_left]

omit hs hc in
/-- The inserted tensor projects to the adjoint of D. Changing the field
on the projected component therefore leaves the complementary term K intact. -/
private theorem insertFiberField {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (P : X →L[ℝ] H) (D : H →L[ℝ] Q) (K : X →L[ℝ] Q)
    (insert : ∀ θ, P ((D.comp P + K).adjoint θ) = D.adjoint θ)
    (A : H →L[ℝ] H) (B : Q →L[ℝ] Q) (move : ∀ z, D (A z) = B (D z)) (u : X) :
    (D.comp P + K).adjoint.adjoint (receiverSeedFiberOp P A u) = B (D (P u)) + K u := by
  let L := D.comp P + K
  have read (z : H) : L (P.adjoint z) = D z := by
    apply ext_inner_right ℝ
    intro θ
    exact (adjoint_inner_right L (P.adjoint z) θ).symm.trans
      ((adjoint_inner_left P (L.adjoint θ) z).trans
        ((congrArg (inner ℝ z) (insert θ)).trans (adjoint_inner_right D z θ)))
  refine (DFunLike.congr_fun (adjoint_adjoint L) (receiverSeedFiberOp P A u)).trans ?_
  change L (u + P.adjoint (A (P u) - P u)) = _
  rw [map_add, read, map_sub, move]
  change D (P u) + K u + (B (D (P u)) - D (P u)) = _
  abel

/-- Pair the X-dependent field with an inserted graph tensor. -/
theorem xInsertPair (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) :
    let M := receiverSeedXField (energyTransverse (n := n) I) B
    ∀ᵐ y ∂volume, ∀ u : energyGraph n I,
      (xInsert I φ hs hc).adjoint (M y u) =
      B y (xProbeForm I φ hs hc u) + (1/2 : ℝ) • I.adjoint (xProbeKinetic I φ hs hc u) := by
  intro M
  let P := energyTransverse (n := n) I
  let D : Column n Q →L[ℝ] Q := scalarTest φ hs hc
  let K := (1/2 : ℝ) • I.adjoint.comp (xProbeKinetic I φ hs hc)
  let L := xInsert I φ hs hc
  have tensor (θ : Q) : P (L θ) = D.adjoint θ :=
    (congrArg P (xInsert_eq I φ hs hc θ)).trans (xProbeAdjoint φ hs hc θ).symm
  filter_upwards [receiverSeedXField_ae (m := n) P B] with y h
  intro u
  let A := (B y).compLpL 2 (volume : Measure (Space n))
  have move (z : Column n Q) : D (A z) = B y (D z) :=
    ColumnTransport.probe_map (B y) (hs.continuous.memLp_of_hasCompactSupport hc) z
  have field : M y = receiverSeedFiberOp P A := h
  exact (congrArg L.adjoint (DFunLike.congr_fun field u)).trans
    (insertFiberField (X := energyGraph n I) (H := Column n Q) P D K tensor A (B y) move u)

end

end ThermalCrystals.Ground.ColdGain
