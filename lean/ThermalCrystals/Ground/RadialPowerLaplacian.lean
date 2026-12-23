module

public import ThermalCrystals.Ground.RadialAffineLaplacian
public import ThermalCrystals.Defs

/-! # The Laplacian of a power of the distance times an affine function -/

@[expose] public noncomputable section
open InnerProductSpace
open scoped Laplacian ContDiff
namespace ThermalCrystals.Ground.FactorizedCorner

private theorem sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x^2)^(p/2) = x^p := by
  rw [← Real.rpow_natCast x 2,← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- The Laplacian of a real radial power times an affine function. In the constant and linear
cases this gives the radial and the dipole coefficients, respectively. -/
theorem laplacian_power_affine {n : ℕ} (p a : ℝ) (l : Euclid n →L[ℝ] ℝ) {x : Euclid n} (hx : x ≠ 0) :
    (Δ (fun z => ‖z‖^p * (a+l z))) x =
      p*(p+n-2)*‖x‖^(p-2)*(a+l x) + 2*p*‖x‖^(p-2)*l x := by
  let q := p/2
  let g := fun s : ℝ => s^q
  let dg := fun s : ℝ => q*s^(q-1)
  let ddg := fun s : ℝ => q*((q-1)*s^(q-1-1))
  have h : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have reg : ContDiffAt ℝ 2 g (‖x‖^2) := Real.contDiffAt_rpow_const_of_ne h.ne'
  have d1 (s : ℝ) (hs : 0 < s) : HasDerivAt g (dg s) s := Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have d2 : HasDerivAt dg (ddg (‖x‖^2)) (‖x‖^2) :=
    (Real.hasDerivAt_rpow_const (p := q-1) (Or.inl h.ne')).const_mul q
  have form := laplacian_radialAffine a l hx reg d1 d2
  have eqn : (fun z : Euclid n => ‖z‖^p*(a+l z)) = radialAffine g a l := by
    funext z; simp [radialAffine,g,q,sq_rpow_half (norm_nonneg _)]
  rw [eqn,form]
  have sub : (‖x‖^2)^(q-1-1)*‖x‖^2 = (‖x‖^2)^(q-1) := by
    rw [← Real.rpow_add_one h.ne']; congr 1; ring
  have pow : (‖x‖^2)^(q-1) = ‖x‖^(p-2) := by
    rw [show q-1 = (p-2)/2 by dsimp [q]; ring,sq_rpow_half (norm_nonneg _)]
  dsimp only [dg,ddg]
  calc _ = (4*q*(q-1)*((‖x‖^2)^(q-1-1)*‖x‖^2) + 2*n*q*(‖x‖^2)^(q-1))*(a+l x) +
              4*q*(‖x‖^2)^(q-1)*l x := by ring
       _ = _ := by rw [sub,pow]; dsimp [q]; ring

/-- The Laplacian of a power of the distance. -/
theorem laplacian_radial_power {n : ℕ} (p : ℝ) {x : Euclid n} (hx : x ≠ 0) :
    (Δ (fun z : Euclid n => ‖z‖^p)) x = p*(p+n-2)*‖x‖^(p-2) := by
  simpa using laplacian_power_affine p 1 (0 : Euclid n →L[ℝ] ℝ) hx

/-- The Laplacian of a power of the distance times a linear function in three dimensions. -/
theorem laplacian_solid_dipole_power (p : ℝ) (l : Euclid 3 →L[ℝ] ℝ) {y : Euclid 3} (hy : y ≠ 0) :
    (Δ (fun z : Euclid 3 => ‖z‖^p*l z)) y = p*(p+3)*‖y‖^(p-2)*l y := by
  have h := laplacian_power_affine p 0 l hy
  simp only [zero_add,Nat.cast_ofNat] at h
  exact h.trans (by ring)

end ThermalCrystals.Ground.FactorizedCorner
