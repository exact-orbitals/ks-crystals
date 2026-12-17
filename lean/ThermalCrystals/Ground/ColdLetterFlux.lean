import ThermalCrystals.Ground.ColdXProbe
import ThermalCrystals.Ground.LiftStepFluxPair
import ThermalCrystals.Ground.LiftFormTerms

/-! # The first form derivative on an X tensor

The Y equation carries the derivative of the coefficient on the masked
root. Insert the X test and move one copy of the tight gate from its
form argument to that root. The signed X flux is negative.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The input u already carries the wide mask from the root equation.
C is the form lift of the tight weight. -/
def letterRoot (C : Q →L[ℝ] Q) (η : Cutoff 3) (u : Column 3 (Column n Q)) :
    Column n (Column 3 Q) :=
  (C.compLpL 2 (volume : Measure Phys)).compLpL 2 volume
    (SliceTransport.inXOrder (cutColumn η u))

/-- Pair the projected flux on an arbitrary fibre. The insertion is
used only through its projection onto the scalar test. -/
private theorem projectedFluxPair (P : E →L[ℝ] Column n Q) (L : Q →L[ℝ] E)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (η : Cutoff 3) (u : Column 3 (Column n Q))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (test : ∀ z, P (L z) = (scalarTest (H := Q) φ hs hc).adjoint z) (a : Column 3 Q) :
    inner ℝ (cutColumn η (m1StepFlux P B u)) (L.compLpL 2 volume a) =
      inner ℝ (secondTagFormAction B (scalarTest φ hs hc
        (SliceTransport.inXOrder (cutColumn η u)))) a := by
  let D : Column n Q →L[ℝ] Q := scalarTest φ hs hc
  have tr := xProbeTranspose φ hs hc (cutColumn η u)
  refine Eq.trans ?_ (congrArg (fun v : Column 3 Q => inner ℝ (secondTagFormAction B v) a) tr.symm)
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutColumn_ae η (m1StepFlux P B u), L.coeFn_compLpL a,
    m1_step_flux_pair P B u, secondTagFormAction_ae B (D.compLpL 2 volume (cutColumn η u)),
    D.coeFn_compLpL (cutColumn η u), cutColumn_ae η u] with y s t pair act d e
  have move : D ((B y).compLpL 2 volume (u y)) = B y (D (u y)) :=
    ColumnTransport.probe_map (B y) (hs.continuous.memLp_of_hasCompactSupport hc) (u y)
  change inner ℝ (cutColumn η (m1StepFlux P B u) y) (L.compLpL 2 volume a y) =
    inner ℝ (secondTagFormAction B (D.compLpL 2 volume (cutColumn η u)) y) (a y)
  have pairing : inner ℝ (m1StepFlux P B u y) (L (a y)) =
      inner ℝ (B y (D (u y))) (a y) :=
    (pair (L (a y))).trans
      ((congrArg (inner ℝ ((B y).compLpL 2 volume (u y))) (test (a y))).trans
        ((adjoint_inner_right D _ _).trans (congrArg (fun z : Q => inner ℝ z (a y)) move)))
  rw [s, t, real_inner_smul_left, pairing, act, d, e, map_smul, map_smul, real_inner_smul_left]

/-- Contract the graph-valued flux with the inserted test. The
projection of that test is the scalar probe's adjoint. -/
theorem xInsertFlux (I : Q →L[ℝ] H) (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (η : Cutoff 3) (u : Column 3 (Column n Q))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : Column 3 Q) :
    inner ℝ (cutColumn η (m1StepFlux (energyTransverse (n := n) I) B u))
      ((xInsert I φ hs hc).compLpL 2 volume a) =
    inner ℝ (secondTagFormAction B (scalarTest φ hs hc
      (SliceTransport.inXOrder (cutColumn η u)))) a := by
  let P := energyTransverse (n := n) I
  have test (z : Q) : P (xInsert I φ hs hc z) = (scalarTest (H := Q) φ hs hc).adjoint z :=
    (congrArg P (xInsert_eq I φ hs hc z)).trans (xProbeAdjoint φ hs hc z).symm
  exact projectedFluxPair (n := n) (Q := Q) (E := energyGraph n I)
    P (xInsert I φ hs hc) B η u φ hs hc test a

/-- Probe the lifted gate and flux on the same column. The minus sign
in the flux cancels the one in the scalar pairing. -/
private theorem probeNegativeFlux (K : H →L[ℝ] H) (F : H →L[ℝ] E)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) (q : Column n H) (z : E) :
    inner ℝ (F (K (probe b q))) z =
      -inner ℝ (probe b (-(F.compLpL 2 volume (K.compLpL 2 volume q)))) z := by
  rw [map_neg, inner_neg_left, neg_neg, ColumnTransport.probe_map F b,
    ColumnTransport.probe_map K b]

/-- The signed Y term is subtracted. With the plus convention for the
X flux we therefore use the negative of the adjoint form action. -/
theorem letterFluxPair (I : Q →L[ℝ] H) (V : E →L[ℝ] Column 3 Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (C : Q →L[ℝ] Q) (P : E →L[ℝ] E)
    (act : ∀ z, V (P z) = C.compLpL 2 volume (V z))
    (comm : ∀ᵐ y ∂volume, ∀ v z : Q, inner ℝ (B y v) (C z) = inner ℝ (B y (C v)) z)
    (η : Cutoff 3) (u : Column 3 (Column n Q))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : E) :
    inner ℝ (cutColumn η (m1StepFlux (energyTransverse (n := n) I) B u))
      ((xInsert I φ hs hc).compLpL 2 volume (V (P (P z)))) =
      -inner ℝ (scalarTest φ hs hc (-((m1FormFlux V B).compLpL 2 volume (letterRoot C η u))))
        (P z) := by
  let q := SliceTransport.inXOrder (cutColumn η u)
  let y := scalarTest φ hs hc q
  have b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  refine (xInsertFlux I B η u φ hs hc (V (P (P z)))).trans ?_
  refine (congrArg (inner ℝ (secondTagFormAction B y)) (act (P z))).trans ?_
  refine (m1_form_move_core V B C comm y (P z)).trans ?_
  exact probeNegativeFlux (C.compLpL 2 (volume : Measure Phys)) (m1FormFlux V B) b q (P z)

end ThermalCrystals.Ground.ColdGain
