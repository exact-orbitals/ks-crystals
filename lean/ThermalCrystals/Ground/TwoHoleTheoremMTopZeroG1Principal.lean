import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Errors
import ThermalCrystals.Ground.PhysicalPrincipalSpatialCut

/-! # The signed receiver drift on the actual field graph -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private cut_drift from ThermalCrystals.Ground.PhysicalPrincipalSpatialCut
open private base_drift_norm from ThermalCrystals.Ground.LiftPrincipalSecondTag

variable {n p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance principalGraphInner (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

private def principalColumnEval {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (a : Column n A) :
    (A →L[ℝ] B) →L[ℝ] Column n B :=
  ((ContinuousLinearMap.id ℝ (A →L[ℝ] B)).compLpL₂ 2 (volume : Measure (Space n))).flip a

private theorem principal_map_sub_sum {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (z : ℝ)
    (v : A) (d : Fin 3 → A) :
    L (z • v - ∑ j, d j) = z • L v - ∑ j, L (d j) := by
  simp only [map_sub, map_sum, map_smul]

def topZeroPrincipalCost (ζ c : ℝ) (cost : List (Fin n) → ℝ) (b : List (Fin n)) : ℝ :=
  |c + ζ^2 / 2| * cost b + ∑ _j : Fin 3, |ζ| * cost b

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The scalar receiver drift commutes with the receiver cutoff. Its
three gradient columns are the ones identified on the same graph. -/
theorem topZero_g1_principal (I : F →L[ℝ] H)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (χ : Cutoff n) (η : Cutoff 3) (ζ c : ℝ) (cost : List (Fin n) → ℝ) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    let Y := tagCutMap (H := H) η
    ∀ w : energyGraph n J,
      TopZeroHasRows p (cutColumn χ (Y.compLpL 2 volume (energyValue J w))) cost →
      (∀ j, TopZeroHasRows p (cutColumn χ (Y.compLpL 2 volume
        (((energyGradient I j).comp R).compLpL 2 volume (energyTransverse J w)))) cost) →
      TopZeroHasRows p (cutColumn χ (Y.compLpL 2 volume
        (((principalSecondTag I ζ c).comp R).compLpL 2 volume (energyTransverse J w))))
        (topZeroPrincipalCost ζ c cost) := by
  intro R J Y w val deriv
  let Z := energyTransverse J w
  let X := tagCutMap (H := Column 3 H) χ
  let D (j : Fin 3) := secondTagDriftMap (H := H) ζ j []
  let L (j : Fin 3) := energyGradient (n := 3) I j
  let V := energyValue (n := 3) I
  letI : NormedSpace ℝ (energyGraph 3 I) := Submodule.normedSpace (energyGraph 3 I)
  let ev := principalColumnEval (B := Column 3 H) (R.compLpL 2 volume Z)
  let liftY := Y.compLpL 2 (volume : Measure (Space n))
  let act := X.comp (liftY.comp ev)
  have value : ev V = energyValue J w := fiber_comp R V Z
  have move (j : Fin 3) : act ((D j).comp (L j)) =
      (D j).compLpL 2 volume (cutColumn χ (liftY (((L j).comp R).compLpL 2 volume Z))) := by
    have comm : Y.comp (D j) = (D j).comp Y := ContinuousLinearMap.ext (cut_drift η ζ j)
    let W := ((L j).comp R).compLpL 2 volume Z
    have eval : ev ((D j).comp (L j)) = (D j).compLpL 2 volume W :=
      (fiber_comp (L j) (D j) (R.compLpL 2 volume Z)).symm.trans
        (congrArg ((D j).compLpL 2 volume) (fiber_comp R (L j) Z))
    have commute : liftY ((D j).compLpL 2 volume W) =
        (D j).compLpL 2 volume (liftY W) :=
      (fiber_comp (D j) Y W).trans ((congrArg (fun K => K.compLpL 2 volume W) comm).trans
        (fiber_comp Y (D j) W).symm)
    exact (congrArg (fun t => cutColumn χ (liftY t)) eval).trans
      ((congrArg (cutColumn χ) commute).trans ((cutColumn_compLp (D j) χ (liftY W)).symm))
  have valRows : TopZeroHasRows p (act V) cost :=
    (congrArg (fun t => TopZeroHasRows p (cutColumn χ (liftY t)) cost) value).mpr val
  have driftRows (j : Fin 3) :
      TopZeroHasRows p (act ((D j).comp (L j))) (fun b => |ζ| * cost b) := by
    rw [move]
    have hd : ‖D j‖ ≤ |ζ| :=
      ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) (base_drift_norm ζ j)
    exact topZero_rows_fiber (D j) hd (deriv j)
  have combined := topZero_rows_sub (topZero_rows_smul (c + ζ^2 / 2) valRows)
    (topZero_rows_sum _ _ driftRows)
  have split : act (principalSecondTag I ζ c) =
      (c + ζ^2 / 2) • act V - ∑ j, act ((D j).comp (L j)) :=
    principal_map_sub_sum act _ V (fun j => (D j).comp (L j))
  have transport : act (principalSecondTag I ζ c) =
      cutColumn χ (liftY (((principalSecondTag I ζ c).comp R).compLpL 2 volume Z)) :=
    congrArg (fun t => cutColumn χ (liftY t)) (fiber_comp R (principalSecondTag I ζ c) Z)
  exact (congrArg (fun t => TopZeroHasRows p t (topZeroPrincipalCost ζ c cost))
    (split.symm.trans transport)).mp combined

end ThermalCrystals.Ground.LiftRegularity
