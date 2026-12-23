module

public import ThermalCrystals.Ground.CoordinateDerivative
public import ThermalCrystals.Ground.TwoTagAdjointTest
public import ThermalCrystals.Ground.OneHoleJetLiftIMS

/-! # The energy of a product of difference quotients

Let `P` be a product of difference quotients in the tag variables, `K` a symmetric spectator
multiplier with form lift `A`, and `χ` a cutoff in the tag variables. Testing the solution `w`
with `P* (χ² K² P w)` controls the full energy of `χ K P w`. The errors are the localization
error of the cutoff, `½ ‖∇χ K P w‖²`, and the localization error `‖χ E P w‖²` of the spectator
form.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity


variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The steps of the product of difference quotients along `a` with the common step `h`. -/
def commonSteps (a : List (Fin n)) (h : ℝ) : List (CoordinateStep n) := a.map fun i => (i, h)

theorem coordinateEnergyStep_eq (I : F →L[ℝ] H) (s : CoordinateStep n) (w : energyGraph n I) :
    coordinateEnergyStep I s 1 w =
      energyDifference I (EuclideanSpace.single s.1 (1:ℝ)) s.2 w := by
  simp only [coordinateEnergyStep, energyDifference, CoordinateStep.shift, one_smul]

theorem coordinateEnergyStep_neg_eq (I : F →L[ℝ] H) (s : CoordinateStep n) (w : energyGraph n I) :
    coordinateEnergyStep I s (-1) w =
      -energyDifference I (EuclideanSpace.single s.1 (1:ℝ)) (-s.2) w := by
  simp only [coordinateEnergyStep, energyDifference, CoordinateStep.shift, neg_smul, one_smul,
    inv_neg, neg_neg]

theorem coordinateEnergyStep_adjoint (I : F →L[ℝ] H) (s : CoordinateStep n)
    (u v : energyGraph n I) :
    inner ℝ (coordinateEnergyStep I s 1 u) v = inner ℝ u (coordinateEnergyStep I s (-1) v) := by
  rw [coordinateEnergyStep_eq, coordinateEnergyStep_neg_eq, energyDifference_adjoint,
    inner_neg_right]

theorem coordinateEnergyProduct_adjoint (I : F →L[ℝ] H) (ss : List (CoordinateStep n))
    (u v : energyGraph n I) :
    inner ℝ (coordinateEnergyProduct I ss u) v = inner ℝ u (adjointEnergyProduct I ss v) := by
  induction ss generalizing u with
  | nil => rfl
  | cons s ss ih =>
    change inner ℝ (coordinateEnergyProduct I ss (coordinateEnergyStep I s 1 u)) v =
      inner ℝ u (coordinateEnergyStep I s (-1) (adjointEnergyProduct I ss v))
    rw [ih, coordinateEnergyStep_adjoint]

theorem coordinateEnergyProduct_value (I : F →L[ℝ] H) (a : List (Fin n)) (h : ℝ)
    (w : energyGraph n I) :
    energyValue I (coordinateEnergyProduct I (commonSteps a h) w) =
      differenceProduct a h (energyValue I w) := by
  induction a generalizing w with
  | nil => rfl
  | cons i a ih =>
    change energyValue I (coordinateEnergyProduct I (commonSteps a h)
      (coordinateEnergyStep I (i, h) 1 w)) = _
    rw [ih, coordinateEnergyStep_eq, energyDifference_value, differenceProduct_cons,
      ← differenceProduct_difference, coordinateDifference_apply]

/-- The value of an adjoint product of quotients pairs as the product of quotients. -/
theorem inner_adjointEnergyProduct_value (I : F →L[ℝ] H) (a : List (Fin n)) (h : ℝ)
    (G : Column n H) (w : energyGraph n I) :
    inner ℝ G (energyValue I (adjointEnergyProduct I (commonSteps a h) w)) =
      inner ℝ (differenceProduct a h G) (energyValue I w) := by
  induction a generalizing G with
  | nil => rfl
  | cons i a ih =>
    change inner ℝ G (energyValue I (coordinateEnergyStep I (i, h) (-1)
      (adjointEnergyProduct I (commonSteps a h) w))) = _
    rw [coordinateEnergyStep_neg_eq, map_neg, energyDifference_value, inner_neg_right,
      ← difference_adjoint, ← coordinateDifference_apply, ih, differenceProduct_difference,
      differenceProduct_cons]

/-- **Energy of a localized product of difference quotients.** -/
theorem quotient_energy_le (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y)
    (compat : I.comp A = K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖ ^ 2 ≤ inner ℝ f (A (A f)) + ‖E (I f)‖ ^ 2)
    (χ : Cutoff n) (ss : List (CoordinateStep n)) (w : energyGraph n I) :
    ‖cutEnergy I χ (transverseMask I A K compat (coordinateEnergyProduct I ss w))‖ ^ 2 ≤
      inner ℝ w (localizedAdjointVector I A K compat χ ss w) +
      (1/2 : ℝ) * (∑ j, ‖cutColumn (cutDeriv j χ) (K.compLpL 2 volume
        (energyValue I (coordinateEnergyProduct I ss w)))‖ ^ 2) +
      ‖cutColumn χ (E.compLpL 2 volume (energyValue I (coordinateEnergyProduct I ss w)))‖ ^ 2 := by
  set v := coordinateEnergyProduct I ss w with hv
  have sq := squared_mask_energy I A K E compat sym ims (cutEnergy I χ v)
  rw [cut_mask_pair I A K compat sym χ v, transverseMask_cutEnergy, cutEnergy_value,
    cutColumn_compLp] at sq
  have test : inner ℝ w (localizedAdjointVector I A K compat χ ss w) =
      inner ℝ v (transverseMask I A K compat (transverseMask I A K compat
        (cutEnergy I χ (cutEnergy I χ v)))) := by
    rw [localizedAdjointVector, ← coordinateEnergyProduct_adjoint]
    simp only [transverseMask_cutEnergy, ← hv]
  rw [test]
  exact sq

end ThermalCrystals.Ground.LiftRegularity
