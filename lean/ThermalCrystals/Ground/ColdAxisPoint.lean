import ThermalCrystals.Ground.LiftDriftTest
import ThermalCrystals.Ground.LiftMeasuredJet

/-! # Radial forcing on a single axis -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One radial operator, evaluated in either coordinate of the product. -/
def axisPoint (κ C : ℝ) (x : Space n) (u : H) (d : Fin n → H) : H :=
  (C + κ^2/2) • u - ∑ i, liftDriftComponent κ i x • d i

private theorem shift_sub_drift {V : Type*} [AddCommGroup V] [Module ℝ V] (s d : V) :
    s - d = 0 + (-1 : ℝ) • d + s := by
  rw [zero_add, neg_one_smul, sub_eq_add_neg, add_comm]

/-- The signed X term on the physical gradients, before applying any observation. -/
theorem originalXForce_read (I : Q →L[ℝ] H) (κ : ℝ) (v : energyGraph n I) :
    ⇑(originalDriftForcing I κ (fun _ => 0) v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x) := by
  let a := fun i => xDriftTest κ i (energyGradient I i v)
  have eq : originalDriftForcing I κ (fun _ => 0) v =
      (κ^2/2) • energyValue I v - ∑ i, a i := by
    rw [originalDriftForcing, jetColumnZero]
    exact (shift_sub_drift _ (∑ i, a i)).symm
  rw [eq]
  filter_upwards [Lp.coeFn_sub ((κ^2/2) • energyValue I v) (∑ i, a i),
    Lp.coeFn_smul (κ^2/2) (energyValue I v), Lp.coeFn_finsetSum Finset.univ a,
    ae_all_iff.mpr (fun i => xDriftTest_ae κ i (energyGradient I i v))]
    with x row val sum slots
  simpa only [Pi.sub_apply, val, sum, Finset.sum_apply, a, fun i => slots i,
    Pi.smul_apply, axisPoint, zero_add] using row

end ThermalCrystals.Ground.ColdGain
