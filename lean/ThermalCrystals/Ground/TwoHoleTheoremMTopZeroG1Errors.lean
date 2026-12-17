import ThermalCrystals.Ground.LiftGraphCut
import ThermalCrystals.Ground.LiftSecondTagFormDomain
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine

/-! # Both chart errors at the same ordered X cost as the matched kinetic field -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance g1ErrorGraphInner (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

private def evalColumn {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (a : Column n A) :
    (A →L[ℝ] B) →L[ℝ] Column n B :=
  ((ContinuousLinearMap.id ℝ (A →L[ℝ] B)).compLpL₂ 2 (volume : Measure (Space n))).flip a

private theorem map_half_sum {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) (f g : Fin 3 → A) :
    L (∑ j, (f j + (1 / 2 : ℝ) • g j)) = ∑ j, (L (f j) + (1 / 2 : ℝ) • L (g j)) := by
  simp only [map_sum, map_add, map_smul]

private theorem rows_half_sum (f g : Fin 3 → Column n (Column 3 H))
    (c d : Fin 3 → List (Fin n) → ℝ)
    (hf : ∀ j, TopZeroHasRows p (f j) (c j)) (hg : ∀ j, TopZeroHasRows p (g j) (d j)) :
    TopZeroHasRows p (∑ j, (f j + (1 / 2 : ℝ) • g j))
      (fun a => ∑ j, (c j a + |(1 / 2 : ℝ)| * d j a)) :=
  topZero_rows_sum _ _ (fun j => topZero_rows_add (hf j) (topZero_rows_smul (1 / 2) (hg j)))

private theorem derivative_support {m : ℕ} (i : Fin m) (χ : Cutoff m) :
    tsupport (⇑(cutDeriv i χ)) ⊆ tsupport (⇑χ) :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))

/-- The X-cut error acts on the state after the spatial receiver cut. -/
def topZeroXErrorCost (χ : Cutoff n) (η : Cutoff 3) (C : ℝ) (b : List (Fin n)) : ℝ :=
  ∑ i : Fin n, (topZeroBoxCost (cutDeriv i χ) η C b +
    |(1 / 2 : ℝ)| * topZeroBoxCost (cutDeriv i (cutDeriv i χ)) η C b)

/-- The receiver-cut error still has the outer X cutoff. -/
def topZeroYErrorCost (χ : Cutoff n) (η : Cutoff 3) (C : ℝ) (b : List (Fin n)) : ℝ :=
  ∑ j : Fin 3, (topZeroBoxCost χ (cutDeriv j η) C b +
    |(1 / 2 : ℝ)| * topZeroBoxCost χ (cutDeriv j (cutDeriv j η)) C b)

theorem topZero_g1_x_error (J : F →L[ℝ] H)
    (A : F →L[ℝ] F) (Y : H →L[ℝ] H) (cmp : J.comp A = Y.comp J)
    (χ : Cutoff n) (η : Cutoff 3) (C : ℝ) (w : energyGraph n J)
    (rows : ∀ α : Cutoff n, tsupport (⇑α) ⊆ tsupport (⇑χ) →
      TopZeroHasRows p (cutColumn α (Y.compLpL 2 volume (energyValue J w)))
        (topZeroBoxCost α η C) ∧
      ∀ i, TopZeroHasRows p (cutColumn α (Y.compLpL 2 volume (energyGradient J i w)))
        (topZeroBoxCost α η C)) :
    TopZeroHasRows p (chartError J χ (transverseMask J A Y cmp w)) (topZeroXErrorCost χ η C) := by
  simp only [chartError, transverseMask_gradient, transverseMask_value]
  refine topZero_rows_sum _
    (fun i b => topZeroBoxCost (cutDeriv i χ) η C b +
      |(1 / 2 : ℝ)| * topZeroBoxCost (cutDeriv i (cutDeriv i χ)) η C b) ?_
  intro i
  have s := derivative_support i χ
  exact topZero_rows_add ((rows _ s).2 i)
    (topZero_rows_smul (1 / 2) (rows _ ((derivative_support i _).trans s)).1)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Evaluate the receiver error as a linear function of its multiplier
before expanding the sum. This keeps all equalities in the column space. -/
theorem topZero_g1_y_error (I : F →L[ℝ] H)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (χ : Cutoff n) (η : Cutoff 3) (C : ℝ) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    let E := (topZeroChartErrorMap I η).comp R
    ∀ w : energyGraph n J,
      (∀ β : Cutoff 3, tsupport (⇑β) ⊆ tsupport (⇑η) →
        let Y := tagCutMap (H := H) β
        TopZeroHasRows p (cutColumn χ (Y.compLpL 2 volume (energyValue J w)))
          (topZeroBoxCost χ β C) ∧
        ∀ j, TopZeroHasRows p (cutColumn χ (Y.compLpL 2 volume
          (((energyGradient I j).comp R).compLpL 2 volume (energyTransverse J w))))
          (topZeroBoxCost χ β C)) →
      TopZeroHasRows p (cutColumn χ (E.compLpL 2 volume (energyTransverse J w)))
        (topZeroYErrorCost χ η C) := by
  intro R J E w rows
  let Z := energyTransverse J w
  let X := tagCutMap (H := Column 3 H) χ
  letI : NormedSpace ℝ (energyGraph 3 I) := Submodule.normedSpace (energyGraph 3 I)
  let ev := evalColumn (B := Column 3 H) (R.compLpL 2 volume Z)
  have move (β : Cutoff 3) (L : energyGraph 3 I →L[ℝ] Column 3 H) :
      X (ev ((tagCutMap β).comp L)) =
        cutColumn χ ((tagCutMap β).compLpL 2 volume ((L.comp R).compLpL 2 volume Z)) := by
    let Y := tagCutMap (H := H) β
    exact congrArg (cutColumn χ) (((fiber_comp L Y (R.compLpL 2 volume Z)).symm).trans
      (congrArg (Y.compLpL 2 volume) (fiber_comp R L Z)))
  have transport : X (ev (topZeroChartErrorMap I η)) =
      cutColumn χ (E.compLpL 2 volume Z) :=
    congrArg (cutColumn χ) (fiber_comp R (topZeroChartErrorMap I η) Z)
  let f (j : Fin 3) := (tagCutMap (H := H) (cutDeriv j η)).comp (energyGradient (n := 3) I j)
  let g (j : Fin 3) := (tagCutMap (H := H) (cutDeriv j (cutDeriv j η))).comp (energyValue (n := 3) I)
  have split : X (ev (topZeroChartErrorMap I η)) =
      ∑ j, (X (ev (f j)) + (1 / 2 : ℝ) • X (ev (g j))) := map_half_sum (X.comp ev) f g
  have fRows (j : Fin 3) :
      TopZeroHasRows p (X (ev (f j))) (topZeroBoxCost χ (cutDeriv j η) C) := by
    dsimp only [f]
    rw [move]
    exact (rows _ (derivative_support j η)).2 j
  have gRows (j : Fin 3) :
      TopZeroHasRows p (X (ev (g j))) (topZeroBoxCost χ (cutDeriv j (cutDeriv j η)) C) := by
    dsimp only [g]
    rw [move]
    exact (rows _ ((derivative_support j (cutDeriv j η)).trans (derivative_support j η))).1
  have assembled := rows_half_sum (fun j => X (ev (f j))) (fun j => X (ev (g j))) _ _ fRows gRows
  exact (congrArg (fun u => TopZeroHasRows p u (topZeroYErrorCost χ η C))
    (split.symm.trans transport)).mp assembled

end ThermalCrystals.Ground.LiftRegularity
