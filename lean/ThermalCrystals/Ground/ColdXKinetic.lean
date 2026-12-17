import ThermalCrystals.Ground.ColdXProbe
import ThermalCrystals.Ground.LiftEnergyTests
import ThermalCrystals.Ground.LiftTransverseMask

/-! # Read the kinetic energy by testing the transposed value -/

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

variable {n : ℕ} (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)

local notation "V" => energyValue (n := n) I
local notation "Jx" => J.compLpL 2 (volume : Measure (Space n))
local notation "Jy" => J.compLpL 2 (volume : Measure Phys)
local notation "K" => xProbeKinetic I φ hs hc
local notation "D" => scalarTest (H := H) φ hs hc

theorem xProbeMasked (u : Column 3 (Column n H)) :
    scalarTest φ hs hc (SliceTransport.inXOrder ((Jx).compLpL 2 volume u)) =
      (Jy) ((D).compLpL 2 volume u) := by
  rw [xProbeTranspose]
  exact (ColumnTransport.intertwine D Jx J
    (ColumnTransport.probe_comp J (hs.continuous.memLp_of_hasCompactSupport hc)) u).symm

/-- Combine the scalar tests before lifting the observation to a Y column. -/
private theorem negativeTestSum (d : Fin n → Cutoff n) (u : Column n H) :
    let t : Cutoff n := -(∑ i, d i)
    scalarTest t t.contDiff t.hasCompactSupport u =
      ∑ i, -scalarTest (d i) (d i).contDiff (d i).hasCompactSupport u := by
  intro t
  have hi (i : Fin n) : Integrable (fun x => d i x • u x) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (d i).continuous (d i).hasCompactSupport
  simp only [t, scalarTest, probe_apply, FunLike.coe_neg, FunLike.coe_sum, Pi.neg_apply,
    Finset.sum_apply, neg_smul, Finset.sum_smul, integral_neg, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (integral_finsetSum Finset.univ (fun i _ => hi i))

private def kineticTest (χ : Cutoff n) : Cutoff n :=
  -(∑ i, cutDeriv i (cutDeriv i χ))

/-- Weak integration by parts identifies the kinetic observation with
one test of the graph value against the negative Laplacian of χ. -/
private theorem kineticByValue (χ : Cutoff n) :
    xProbeKinetic I χ χ.contDiff χ.hasCompactSupport =
      (scalarTest (kineticTest χ) (kineticTest χ).contDiff
        (kineticTest χ).hasCompactSupport).comp V := by
  apply ContinuousLinearMap.ext
  intro w
  let d (i : Fin n) := cutDeriv i (cutDeriv i χ)
  refine Eq.trans ?_ (negativeTestSum d (V w)).symm
  simp only [xProbeKinetic, sum_apply, comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let τ := cutDeriv i χ
  let e := EuclideanSpace.single i (1 : ℝ)
  have weak := (weakGradient_iff_tests (V w) (fun j => energyGradient I j w)).mp
    (energyValue_gradient I w) τ τ.contDiff τ.hasCompactSupport e
  have eq : derivativeTest τ τ.contDiff τ.hasCompactSupport e (V w) +
      scalarTest τ τ.contDiff τ.hasCompactSupport (energyGradient I i w) = 0 := by
    simpa [e, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq'] using weak
  exact eq_neg_of_add_eq_zero_right eq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An X derivative is observed with the derivative of the test.
Moving that derivative onto the test in each graph gives the same sign. -/
theorem kineticTranspose (X : E →L[ℝ] Column 3 H)
    (u : energyGraph 3 V) (w : energyGraph n X)
    (hit : energyValue X w =
      SliceTransport.inXOrder ((Jx).compLpL 2 volume (energyValue V u))) :
    xProbeKinetic X φ hs hc w =
      (Jy) ((K).compLpL 2 volume (energyTransverse V u)) := by
  let χ : Cutoff n := ⟨φ, hs, hc, fun _ _ => trivial⟩
  let τ := kineticTest χ
  let A := scalarTest (H := H) τ τ.contDiff τ.hasCompactSupport
  let C := scalarTest (H := Column 3 H) τ τ.contDiff τ.hasCompactSupport
  let s := energyTransverse V u
  have right : (K).compLpL 2 volume s = A.compLpL 2 volume (energyValue V u) :=
    (congrArg (fun T : energyGraph n I →L[ℝ] H =>
      T.compLpL 2 (volume : Measure Phys) s) (kineticByValue I χ)).trans
        (fiber_comp V A s).symm
  have left : xProbeKinetic X φ hs hc w = C (energyValue X w) :=
    DFunLike.congr_fun (kineticByValue X χ) w
  have test := xProbeMasked J τ τ.contDiff τ.hasCompactSupport (energyValue V u)
  exact left.trans ((congrArg C hit).trans (test.trans (congrArg Jy right.symm)))

end ThermalCrystals.Ground.ColdGain
