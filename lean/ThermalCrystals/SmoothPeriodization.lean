module

public import ThermalCrystals.LocalWindowDerivative
public import ThermalCrystals.WeightedDerivatives
public import ThermalCrystals.CellCoordinates

/-! The periodization of a smooth function of compact support, with its first and second Cartesian
derivatives. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Interacting
open Crowding

/-- The derivative of the periodization along a line is the periodization of the directional
derivative. -/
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
  simp_rw [←greenProjection_add]
  have line : HasDerivAt (fun r : ℝ => r • v + q) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).add_const q
  have lift := ((contDiff_lift_of_isSmoothCell S (periodizedSmear_smooth S h hc)).differentiable (by simp)) (t • v+q)
  have result := lift.hasFDerivAt.comp_hasDerivAt t line
  rw [window_periodized_derivative S (h.differentiable (by simp)) hc] at result
  exact result

/-- The periodization of `f`, its first derivatives and its unmixed second derivatives along the
Cartesian axes. -/
def compactProfilePeriodization (S : Lattice) {f : Phys → ℝ} (h : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : WeightedDerivatives.Profile S :=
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

end ThermalCrystals.Interacting
