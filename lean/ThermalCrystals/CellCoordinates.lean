module

public import ThermalCrystals.SupercellGeometry

/-!
# Reduced coordinates and the projection to the cell

The passage between physical and reduced coordinates is linear, and the projections `toCell` and
`Lattice.lift id` to the cell are homomorphisms. `chartLift` is the representative of a point of
the cell in a half-open cube of reduced coordinates.
-/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace ThermalCrystals

/-! ## Physical and reduced coordinates -/

/-- An integer vector as an element of `ℝ³`. -/
def intVector (m : FourierMode) : CoordVector := fun i => (m i : ℝ)

theorem toCoord_add (S : Lattice) (x y : Phys) : toCoord S (x + y) = toCoord S x + toCoord S y :=
  Matrix.mulVec_add _ _ _

theorem toCoord_sub (S : Lattice) (x y : Phys) : toCoord S (x - y) = toCoord S x - toCoord S y :=
  Matrix.mulVec_sub _ _ _

theorem fromCoord_add (S : Lattice) (u v : CoordVector) :
    fromCoord S (u + v) = fromCoord S u + fromCoord S v := by
  simp only [fromCoord, Matrix.mulVec_add]; rfl

theorem fromCoord_sub (S : Lattice) (u v : CoordVector) :
    fromCoord S (u - v) = fromCoord S u - fromCoord S v := by
  simp only [fromCoord, Matrix.mulVec_sub]; rfl

theorem fromCoord_neg (S : Lattice) (u : CoordVector) : fromCoord S (-u) = -fromCoord S u := by
  simp only [fromCoord, Matrix.mulVec_neg, WithLp.toLp_neg]

/-! ## The projection of reduced coordinates -/

theorem toCell_add (u v : CoordVector) : toCell (u + v) = toCell u + toCell v := by
  funext i; simp [toCell]

theorem toCell_sub (u v : CoordVector) : toCell (u - v) = toCell u - toCell v := rfl

theorem isOpenQuotientMap_toCell : IsOpenQuotientMap toCell :=
  IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))))

theorem toCell_surjective : Function.Surjective toCell := isOpenQuotientMap_toCell.surjective

/-! ## The projection of physical space -/

theorem toCell_toCoord_zero (S : Lattice) : toCell (toCoord S (0 : Phys)) = 0 := by
  ext i; simp [toCell, toCoord, Matrix.mulVec, dotProduct]

theorem toCell_toCoord_add (S : Lattice) (x y : Phys) :
    toCell (toCoord S (x + y)) = toCell (toCoord S x) + toCell (toCoord S y) := by
  rw [toCoord_add, toCell_add]

theorem toCell_toCoord_sub (S : Lattice) (x y : Phys) :
    toCell (toCoord S (x - y)) = toCell (toCoord S x) - toCell (toCoord S y) := by
  rw [toCoord_sub, toCell_sub]

theorem continuous_toCell_toCoord (S : Lattice) : Continuous fun x => toCell (toCoord S x) :=
  (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
    ((Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)

theorem toCell_toCoord_surjective (S : Lattice) :
    Function.Surjective (fun x => toCell (toCoord S x)) := by
  intro θ
  obtain ⟨u, rfl⟩ := toCell_surjective θ
  exact ⟨fromCoord S u, by simp only [toCoord_fromCoord]⟩

theorem lift_id_add (S : Lattice) (x y : Phys) :
    S.lift id (x + y) = S.lift id x + S.lift id y :=
  toCell_toCoord_add S x y

theorem lift_id_sub (S : Lattice) (x y : Phys) :
    S.lift id (x - y) = S.lift id x - S.lift id y :=
  toCell_toCoord_sub S x y

theorem lift_id_neg (S : Lattice) (x : Phys) : S.lift (id : Cell → Cell) (-x) = -S.lift id x := by
  have h := lift_id_sub S 0 x
  rwa [zero_sub, show S.lift (id : Cell → Cell) 0 = 0 from toCell_toCoord_zero S, zero_sub] at h

/-- The lift of a smooth function on the cell is smooth on physical space. -/
theorem contDiff_lift_of_isSmoothCell (S : Lattice) {f : Cell → ℝ} (h : IsSmoothCell f) :
    ContDiff ℝ ∞ (S.lift f) := by
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  exact h.comp T.contDiff

theorem stronglyMeasurable_lift_shift {β : Type*} [TopologicalSpace β] (S : Lattice)
    (c : Phys) {f : Cell → β} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x : Phys => S.lift f (c + x)) :=
  hf.comp_measurable ((measurable_liftId S).comp (measurable_const.add measurable_id))

/-- The physical representative of `θ` whose reduced coordinates lie in the half-open cube with
lower corner `a`. -/
def chartLift (S : Lattice) (a : CoordVector) (θ : Cell) : Phys :=
  fromCoord S ((UnitAddTorus.measurableEquivPiIoc a) θ).1

end ThermalCrystals
