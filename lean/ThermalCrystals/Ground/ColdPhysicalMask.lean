import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.LiftTransverseMask
import ThermalCrystals.Ground.PhysicalSecondTagFlux
import ThermalCrystals.Ground.LiftScalarTransport
import ThermalCrystals.Ground.ColdRootForm

/-! # One spectator mask for complex and real testing

The physical radius is converted to cell coordinates by the complex mask.
Use its symmetry before and after restricting scalars on the same column.
-/

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground.ColdGain
open MeasureTheory
open PhysicalBoundary Transport LiftRegularity GroundCell
attribute [local instance] physicalFluxColumnReal

/-- Symmetry in cell coordinates holds for every spectator count and radius. -/
theorem cellMask_complex_symmetric (S : Lattice) (n : ℕ) (X Y : Cell) (r : ℝ) :
    (twoHoleSmoothMask S n X Y r).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleSmoothMask S n X Y r)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The real-linear action of the spectator mask at physical radius r. -/
abbrev physicalMask (E : GroundCell M l hl) (c R : Phys) (r : ℝ) :=
  (E.twoHolePhysicalSmoothMask c R r).restrictScalars ℝ

theorem physicalMask_complex_symmetric (E : GroundCell M l hl) (c R : Phys) (r : ℝ) :
    (E.twoHolePhysicalSmoothMask c R r).toLinearMap.IsSymmetric :=
  cellMask_complex_symmetric (Λ.supercell l hl) (M.q*l^3-2)
    (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) (maskCellRadius l r)

theorem physicalMask_symmetric (E : GroundCell M l hl) (c R : Phys) (r : ℝ) :
    (physicalMask E c R r).toLinearMap.IsSymmetric :=
  ScalarTransport.symmetric (A := E.twoHolePhysicalSmoothMask c R r)
    (physicalMask_complex_symmetric E c R r)

theorem physicalMask_norm_le (E : GroundCell M l hl) (c R : Phys) (r : ℝ) :
    ‖physicalMask E c R r‖ ≤ 1 := by
  rw [physicalMask, ContinuousLinearMap.norm_restrictScalars]
  exact norm_twoHoleSmoothMask_le (Λ.supercell l hl) (M.q*l^3-2)
    (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) (maskCellRadius l r)

/-- A map commuting with the δ mask sees two copies of it after the
half-width mask drops out. The 2δ mask then absorbs both copies. -/
theorem physicalMaskRead (E : GroundCell M l hl) (c R : Phys) {δ : ℝ} (hδ : 0 < δ) :
    let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
    let F := E.twoHolePhysicalSmoothMask c R (δ/2)
    let J := E.twoHolePhysicalSmoothMask c R δ
    let T := E.twoHolePhysicalSmoothMask c R (2*δ)
    ∀ B : K → K, (∀ v, B (J v) = J (B v)) → ∀ v : K,
      J (B (J (F v))) = J (J (B v)) ∧ T (J (B (J (F v)))) = T (B v) := by
  intro K F J T B comm v
  have crop : J (F v) = J v :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
      (show 2*(δ/2) ≤ δ by linarith) v
  have read : J (B (J (F v))) = J (J (B v)) := by
    rw [crop]
    exact congrArg J (comm v)
  have collapse (x : K) : T (J x) = T x :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl x
  exact ⟨read, by rw [read, collapse, collapse]⟩

/-- Every observation factoring through T takes values on the plateau of J. -/
def FixesObservations {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J T : H →L[ℝ] H) : Prop :=
  ∀ O W : Column 3 H →L[ℝ] Column 3 H,
    (∀ v, O v = T.compLpL 2 volume (W v)) →
    (J.compLpL 2 (volume : Measure Phys)).comp O = O

private theorem fixesObservations_of_comp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J T : H →L[ℝ] H} (fix : J.comp T = T) : FixesObservations J T := by
  intro O W factor
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.comp_apply, factor, fiber_comp, fix]

/-- The depth-two mask puts every observation on the plateau of the first mask. -/
theorem physicalObservationFixed (E : GroundCell M l hl) (c R : Phys) {δ : ℝ} (hδ : 0 < δ) :
    FixesObservations (physicalMask E c R δ) (physicalMask E c R (2*δ)) :=
  fixesObservations_of_comp (ContinuousLinearMap.ext fun u =>
    E.twoHolePhysicalSmoothMask_comp_of_two_le' c R hδ le_rfl u)

end ThermalCrystals.Ground.ColdGain
