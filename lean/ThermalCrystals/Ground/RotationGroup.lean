module

public import ThermalCrystals.Ground.InvariantOrientationLaw
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Proper rotations

The group of proper rotations with its normalized Haar measure, and the twist by a radial angle
profile. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric TopologicalSpace
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.Transport
open Interacting

/-- The determinant on the orthogonal operators of space. -/
def orthogonalDet : unitary (Phys →L[ℝ] Phys) →* ℝ where
  toFun U := U.val.det
  map_one' := LinearMap.det_id
  map_mul' U V := LinearMap.det_comp U.val.toLinearMap V.val.toLinearMap

/-- The group of proper rotations. -/
abbrev RotationGroup := ↥(orthogonalDet.ker)

/-- The action of a proper rotation on space. -/
def rotationAction (U : RotationGroup) : Phys ≃ₗᵢ[ℝ] Phys :=
  Unitary.linearIsometryEquiv U.val

/-- The star on real Hilbert space operators is the continuous adjoint. -/
local instance rotationGroupContinuousStar : ContinuousStar (Phys →L[ℝ] Phys) where
  continuous_star :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Phys) (F := Phys)).continuous

/-- Use the topology induced from the unitary group on the determinant kernel. -/
instance rotationGroupTopologicalGroup : IsTopologicalGroup RotationGroup :=
  Topology.IsInducing.subtypeVal.isTopologicalGroup orthogonalDet.ker.subtype

local instance compactOrthogonal : CompactSpace (unitary (Phys →L[ℝ] Phys)) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
  refine (isBounded_closedBall (x := (0 : Phys →L[ℝ] Phys)) (r := 1)).subset fun T hT => ?_
  simp [mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hT]

instance rotationGroupCompact : CompactSpace RotationGroup := by
  have hc : Continuous orthogonalDet :=
    ContinuousLinearMap.continuous_det.comp continuous_subtype_val
  have hclosed : IsClosed (orthogonalDet.ker : Set (unitary (Phys →L[ℝ] Phys))) :=
    isClosed_eq hc continuous_const
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

instance rotationGroupMeasurable : MeasurableSpace RotationGroup := borel _
instance rotationGroupBorel : BorelSpace RotationGroup := ⟨rfl⟩

local instance rotationGroupMeasurableMul : MeasurableMul RotationGroup :=
  ContinuousMul.measurableMul

/-- Normalized Haar measure on the proper rotations, in its right-invariant form. -/
def rotationHaar : Measure RotationGroup :=
  (Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts RotationGroup)).inv

instance rotationHaarProbability : IsProbabilityMeasure rotationHaar where
  measure_univ := by
    rw [rotationHaar, Measure.inv_apply, inv_univ]
    exact Measure.haarMeasure_self

instance rotationHaarRight : rotationHaar.IsMulRightInvariant := by
  unfold rotationHaar
  infer_instance

private def planeFlip (u : Phys) : unitary (Phys →L[ℝ] Phys) :=
  Unitary.linearIsometryEquiv.symm (ℝ ∙ u)ᗮ.reflection

private theorem planeFlip_det {u : Phys} (hu : u ≠ 0) :
    orthogonalDet (planeFlip u) = -1 := by
  change LinearMap.det (ℝ ∙ u)ᗮ.reflection.toLinearMap = -1
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hu, pow_one]

/-- Two vectors of the same length are related by a proper rotation: a reflection carries one to
the other, and a second reflection fixing the image restores the determinant. -/
theorem rotationAction_transitive (v w : Phys) (h : ‖v‖ = ‖w‖) :
    ∃ U : RotationGroup, rotationAction U v = w := by
  by_cases he : v = w
  · exact ⟨1, by change v = w; exact he⟩
  have hw : w ≠ 0 := by
    intro hz
    apply he
    rw [hz, ← norm_eq_zero, h, hz, norm_zero]
  have hn : (ℝ ∙ w)ᗮ ≠ ⊥ := by
    intro hbot
    have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    rw [hbot, finrank_span_singleton hw] at hdim
    norm_num [Phys, finrank_euclideanSpace_fin] at hdim
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hw' : w ∈ (ℝ ∙ u)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu)
  have hdet : orthogonalDet (planeFlip u * planeFlip (v - w)) = 1 := by
    rw [map_mul, planeFlip_det hne, planeFlip_det (sub_ne_zero.mpr he)]
    norm_num
  refine ⟨⟨planeFlip u * planeFlip (v - w), hdet⟩, ?_⟩
  change (ℝ ∙ u)ᗮ.reflection ((ℝ ∙ (v - w))ᗮ.reflection v) = w
  rw [Submodule.reflection_sub h, Submodule.reflection_mem_subspace_eq_self hw']

/-- The normalized Haar measure of the proper rotations is an orientation law. -/
theorem rotationHaar_orientationLaw : OrientationLaw rotationHaar rotationAction := by
  refine orientationLaw_of_rightInvariant rotationHaar rotationAction ?_ (fun _ _ _ => rfl)
    rotationAction_transitive
  have h : Continuous (fun p : RotationGroup × Phys => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  exact (h.clm_apply continuous_snd).measurable

/-- The rotation about the third axis by the angle `(t / ℓ) * f z`. -/
def localTwist (ℓ t : ℝ) (f : Phys → ℝ) (z : Phys) : Phys :=
  let α := (t / ℓ) * f z
  !₂[Real.cos α * z 0 - Real.sin α * z 1,
     Real.sin α * z 0 + Real.cos α * z 1, z 2]

/-- The displacement of the twist, scaled by `ℓ`. -/
def twistDisplacement (ℓ t : ℝ) (f : Phys → ℝ) (z : Phys) : Phys :=
  ℓ • (localTwist ℓ t f z - z)

/-- If the ball of radius `2ρ` embeds in the torus and `x` in this ball is farther than `s` from
`c`, then `x` is farther than `s` from every image of `c`. -/
theorem dist_image_gt_of_mem_ball {S : Lattice} {c x : Phys} {ρ s : ℝ}
    (hfit : ChartFits S ρ) (hx : ‖x - c‖ ≤ 2 * ρ) (hs : s < ‖x - c‖) :
    ∀ y, reducePosition S y = reducePosition S x - reducePosition S c → s < ‖y‖ := by
  intro y hy
  by_contra! h
  have hproj : reducePosition S (c + y) = reducePosition S x := by
    rw [reducePosition_add, hy]
    abel
  have hsmall : ‖c + y - c‖ ≤ 2 * ρ := by
    rw [add_sub_cancel_left]
    exact h.trans (hs.le.trans hx)
  have hxy := chartPoint_reducePosition_of_le_two_mul hfit hsmall
  rw [hproj, chartPoint_reducePosition_of_le_two_mul hfit hx] at hxy
  rw [hxy, add_sub_cancel_left] at hs
  exact (not_lt_of_ge h) hs

end ThermalCrystals.Ground.Transport
