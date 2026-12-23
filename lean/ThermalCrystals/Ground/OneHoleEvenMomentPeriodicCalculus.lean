module

public import ThermalCrystals.Ground.OneHoleEvenMomentSpatialMoment
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.EuclideanCalculus

/-! # Smooth real periodic tests for the quartic field identity -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Ground

open Interacting Transport

/-- Smooth real periodic tests with differentiation in physical Cartesian
coordinates and integration in normalized Haar measure. -/
structure PeriodicTest (S : Lattice) where
  val : C(Cell, ℝ)
  smooth : ContDiff ℝ ∞ (S.lift val)

namespace PeriodicTest

variable {S : Lattice}

instance instCoeFun : CoeFun (PeriodicTest S) (fun _ => Cell → ℝ) := ⟨fun f => f.val⟩

theorem continuous (f : PeriodicTest S) : Continuous f := f.val.continuous

/-- The descended physical derivative of a periodic test. -/
def d (j : Fin 3) (f : PeriodicTest S) : PeriodicTest S :=
  let D := evenMoment_periodic_test_partial S (axisVec j) f.val f.smooth
  ⟨D.choose, D.choose_spec.1⟩

theorem d_lift (j : Fin 3) (f : PeriodicTest S) (x : Phys) :
    S.lift (d j f) x = fderiv ℝ (S.lift f) x (EuclideanSpace.single j 1) :=
  (evenMoment_periodic_test_partial S (axisVec j) f.val f.smooth).choose_spec.2.1 x

theorem d_mean (j : Fin 3) (f : PeriodicTest S) : (∫ θ, d j f θ ∂μcell) = 0 :=
  (evenMoment_periodic_test_partial S (axisVec j) f.val f.smooth).choose_spec.2.2

theorem ibp (j : Fin 3) (f g : PeriodicTest S) :
    (∫ θ, f θ * d j g θ ∂μcell) = -(∫ θ, d j f θ * g θ ∂μcell) :=
  evenMoment_periodic_test_ibp S (axisVec j) f.val g.val (d j f).val (d j g).val
    f.smooth g.smooth (d_lift j f) (d_lift j g)

theorem d_comm (i j : Fin 3) (f : PeriodicTest S) (θ : Cell) :
    d i (d j f) θ = d j (d i f) θ := by
  obtain ⟨x, rfl⟩ := toCell_toCoord_surjective S θ
  change S.lift (d i (d j f)) x = S.lift (d j (d i f)) x
  rw [d_lift, d_lift]
  have hd (a : Fin 3) : S.lift (d a f) =
      fun y => fderiv ℝ (S.lift f) y (EuclideanSpace.single a 1) :=
    funext (d_lift a f)
  rw [hd j, hd i]
  have h (v : Phys) : fderiv ℝ (fun y => fderiv ℝ (S.lift f) y v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fun y => fderiv ℝ (S.lift f) y) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((f.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [h, h]
  exact (f.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Pointwise product of periodic tests. -/
def mul (f g : PeriodicTest S) : PeriodicTest S :=
  ⟨⟨fun θ => f θ * g θ, f.continuous.mul g.continuous⟩, f.smooth.mul g.smooth⟩

@[simp] theorem mul_apply (f g : PeriodicTest S) (θ : Cell) : mul f g θ = f θ * g θ := rfl

theorem d_mul (j : Fin 3) (f g : PeriodicTest S) (θ : Cell) :
    d j (mul f g) θ = d j f θ * g θ + f θ * d j g θ := by
  obtain ⟨x, rfl⟩ := toCell_toCoord_surjective S θ
  change S.lift (d j (mul f g)) x = S.lift (d j f) x * S.lift g x + S.lift f x * S.lift (d j g) x
  simp_rw [d_lift]
  change fderiv ℝ (fun y => S.lift f y * S.lift g y) x _ = _
  rw [fderiv_fun_mul (f.smooth.differentiable (by simp) x) (g.smooth.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Sum over the three physical Cartesian directions. -/
def sum (f : Fin 3 → PeriodicTest S) : PeriodicTest S :=
  ⟨⟨fun θ => ∑ j, f j θ, continuous_finsetSum _ fun j _ => (f j).continuous⟩,
    show ContDiff ℝ ∞ (fun x : Phys => ∑ j, S.lift (f j) x) from
      ContDiff.sum fun j _ => (f j).smooth⟩

@[simp] theorem sum_apply (f : Fin 3 → PeriodicTest S) (θ : Cell) :
    sum f θ = ∑ j, f j θ := rfl

theorem d_sum (i : Fin 3) (f : Fin 3 → PeriodicTest S) (θ : Cell) :
    d i (sum f) θ = ∑ j, d i (f j) θ := by
  obtain ⟨x, rfl⟩ := toCell_toCoord_surjective S θ
  change S.lift (d i (sum f)) x = ∑ j, S.lift (d i (f j)) x
  simp_rw [d_lift]
  change fderiv ℝ (fun y => ∑ j, S.lift (f j) y) x _ = _
  rw [fderiv_fun_sum (fun j _ => (f j).smooth.differentiable (by simp) x)]
  rfl

/-- Negative of a periodic test. -/
def neg (f : PeriodicTest S) : PeriodicTest S :=
  ⟨⟨fun θ => -f θ, f.continuous.neg⟩, f.smooth.neg⟩

@[simp] theorem neg_apply (f : PeriodicTest S) (θ : Cell) : neg f θ = -f θ := rfl

theorem d_neg (i : Fin 3) (f : PeriodicTest S) (θ : Cell) :
    d i (neg f) θ = -d i f θ := by
  obtain ⟨x, rfl⟩ := toCell_toCoord_surjective S θ
  change S.lift (d i (neg f)) x = -S.lift (d i f) x
  rw [d_lift, d_lift]
  change fderiv ℝ (fun y => -(S.lift f y)) x _ = _
  rw [fderiv_fun_neg]
  rfl

/-- Integer powers of smooth periodic scalar tests. -/
def pow (f : PeriodicTest S) (a : ℕ) : PeriodicTest S :=
  ⟨⟨fun θ => f θ ^ a, f.continuous.pow a⟩, f.smooth.pow a⟩

@[simp] theorem pow_apply (f : PeriodicTest S) (a : ℕ) (θ : Cell) :
    pow f a θ = f θ ^ a := rfl

theorem d_pow_succ (j : Fin 3) (f : PeriodicTest S) (a : ℕ) (θ : Cell) :
    d j (pow f (a+1)) θ = (a+1 : ℝ) * f θ ^ a * d j f θ := by
  obtain ⟨x, rfl⟩ := toCell_toCoord_surjective S θ
  change S.lift (d j (pow f (a+1))) x =
    (a+1 : ℝ) * (S.lift f x)^a * S.lift (d j f) x
  rw [d_lift, d_lift]
  change fderiv ℝ (fun y => (S.lift f y)^(a+1)) x _ = _
  rw [fderiv_fun_pow (a+1) (f.smooth.differentiable (by simp) x)]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, smul_apply, nsmul_eq_mul, smul_eq_mul]

end PeriodicTest
end ThermalCrystals.Ground
