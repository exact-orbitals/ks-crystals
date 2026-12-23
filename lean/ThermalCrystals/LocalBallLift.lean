module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic
public import ThermalCrystals.ElectronCount
public import ThermalCrystals.SupercellInjectivityRadius

/-! A measurable lift to `ℝ³` of a ball in the supercell that is small enough to project
injectively. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Crowding
open Interacting

/-- For a ball with radius less than half the shortest period, the inverse of the projection is
measurable on the image of the ball. -/
theorem windowCutoff_lift (S : Lattice) (z : Phys) {R : ℝ} (hR : 0≤R) (small : R<greenInjectivityRadius S) :
    let V := greenProjection S '' closedBall z R
    MeasurableSet V ∧ ∃ L : Cell → Phys, Measurable L ∧
      (∀ x ∈ closedBall z R, L (greenProjection S x)=x) ∧
      ∀ θ ∈ V, greenProjection S (L θ)=θ ∧ L θ ∈ closedBall z R := by
  classical
  intro V
  let C := closedBall z R
  let pr := fun x : C => greenProjection S x.val
  have inj : Function.Injective pr := by
    intro x y eq
    have zero (i : Fin 3) : (((toCoord S x.val i - toCoord S y.val i : ℝ) : UnitAddCircle))=0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun eq i)
    choose v hv using fun i => (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (zero i)
    have coord : (fun i => (v i:ℝ)) = toCoord S x.val - toCoord S y.val := by
      funext i; simpa using hv i
    have vec : greenLatticeVector S v = x.val-y.val := by
      rw [greenLatticeVector,coord]
      simpa only [fromCoord,Matrix.mulVec_sub,WithLp.toLp_sub] using
        (congrArg₂ (· - ·) (fromCoord_toCoord S x.val) (fromCoord_toCoord S y.val))
    by_cases h : v=0
    · have zv : greenLatticeVector S v=0 := by
        simp [h,greenLatticeVector,fromCoord]
        exact Matrix.mulVec_zero _
      exact Subtype.ext (sub_eq_zero.mp (vec.symm.trans zv))
    · have lower := (greenInjectivityRadius_spec S).2.2 v h
      rw [vec,← dist_eq_norm] at lower
      have upper := dist_triangle_right x.val y.val z
      have hx := mem_closedBall.mp x.property
      have hy := mem_closedBall.mp y.property
      linarith
  have mp : Measurable pr := (measurable_liftId S).comp measurable_subtype_coe
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall z R)
  have emb := mp.measurableEmbedding inj
  have range : Set.range pr=V := by ext θ; simp [pr,V,C]
  let : Nonempty C := ⟨⟨z,mem_closedBall_self hR⟩⟩
  let L := fun θ => (emb.invFun θ).val
  have left (x) (hx : x ∈ C) : L (greenProjection S x)=x :=
    congrArg Subtype.val (emb.leftInverse_invFun (⟨x,hx⟩ : C))
  refine ⟨range ▸ emb.measurableSet_range,L,measurable_subtype_coe.comp emb.measurable_invFun,left,?_⟩
  rintro θ ⟨x,hx,rfl⟩
  rw [left x hx]
  exact ⟨rfl,hx⟩

end ThermalCrystals.Crowding
