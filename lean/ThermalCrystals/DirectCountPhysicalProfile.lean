import ThermalCrystals.LocalWindowPhysicalDerivative
import ThermalCrystals.WardAbsorptionPilot

/-! # Cartesian jets of physical supercell periodizations -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary
open BlobBudget

theorem projection_sum (S : Lattice) (p q : Phys) :
    greenProjection S (p+q) = greenProjection S p + greenProjection S q := by
  change toCell (S.A⁻¹.mulVec (p+q).ofLp) = _
  rw [WithLp.ofLp_add,Matrix.mulVec_add]
  rfl

theorem smooth_physical_lift (S : Lattice) {f : Cell → ℝ} (h : IsSmoothCell f) :
    ContDiff ℝ ∞ (S.lift f) := by
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  exact h.comp T.contDiff

/-- Derivative through every seam along the actual physical line. -/
theorem periodized_along (S : Lattice) {f : Phys → ℝ} (h : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (v : Phys) (θ : Cell) (t : ℝ) :
    HasDerivAt (fun r : ℝ => periodizedSmear S f (greenProjection S (r • v)+θ))
      (periodizedSmear S (fun x => fderiv ℝ f x v) (greenProjection S (t • v)+θ)) t := by
  have onto : Function.Surjective toCell :=
    (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
  obtain ⟨a,ha⟩ := onto θ
  let q := fromCoord S a
  have eqn : greenProjection S q = θ := by
    change toCell (toCoord S (fromCoord S a))=θ
    rwa [toCoord_fromCoord]
  rw [←eqn]
  simp_rw [←projection_sum]
  have line : HasDerivAt (fun r : ℝ => r • v + q) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).add_const q
  have lift := ((smooth_physical_lift S (periodizedSmear_smooth S h hc)).differentiable (by simp)) (t • v+q)
  have result := lift.hasFDerivAt.comp_hasDerivAt t line
  rw [window_periodized_derivative S (h.differentiable (by simp)) hc] at result
  exact result

/-- The value and its first two diagonal derivatives are periodized from
one compact smooth Euclidean function. -/
def compactPhysicalProfile (S : Lattice) {f : Phys → ℝ} (h : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : WardPilot.Profile S :=
  let C := fun (g : Phys → ℝ) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) =>
    (⟨periodizedSmear S g,continuous_of_isSmoothCell (periodizedSmear_smooth S hg cg)⟩ : C(Cell,ℝ))
  let D := fun (g : Phys → ℝ) (j : Fin 3) x => fderiv ℝ g x (EuclideanSpace.single j 1)
  let smooth := fun {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin 3) =>
    (hg.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=EuclideanSpace.single j (1:ℝ)))
  let compact := fun {g : Phys → ℝ} (cg : HasCompactSupport g) (j : Fin 3) => cg.fderiv_apply ℝ (EuclideanSpace.single j (1:ℝ))
  { val := C f h hc
    d := fun j => C (D f j) (smooth h j) (compact hc j)
    dd := fun j => C (D (D f j) j) (smooth (smooth h j) j) (compact (compact hc j) j)
    deriv := fun j θ t => periodized_along S h hc _ θ t
    deriv₂ := fun j θ t => periodized_along S (smooth h j) (compact hc j) _ θ t }

end ThermalCrystals.PhysicalBoundary
