import ThermalCrystals.Ground.FactorizedCornerLaplacian

/-! # The physical Coulomb eigenvalue of the degree-one exponential dipole -/

noncomputable section
open InnerProductSpace
open scoped Laplacian ContDiff
namespace ThermalCrystals.Ground.FactorizedCorner

/-- The square-root change of radius gives the degree-one radial Laplacian in three dimensions. -/
theorem laplacian_dipole_profile {f df ddf : ℝ → ℝ} (l : Space 3 →L[ℝ] ℝ) {y : Space 3} (hy : y ≠ 0)
    (reg : ContDiffAt ℝ 2 f ‖y‖) (h1 : ∀ s > 0, HasDerivAt f (df s) s)
    (h2 : HasDerivAt df (ddf ‖y‖) ‖y‖) :
    (Δ (fun z : Space 3 => f ‖z‖ * l z)) y = (ddf ‖y‖ + (4/‖y‖)*df ‖y‖)*l y := by
  let g := fun s => f (Real.sqrt s)
  let dg := fun s => df (Real.sqrt s)/(2*Real.sqrt s)
  let ddg := fun s => (ddf (Real.sqrt s)*(1/(2*Real.sqrt s))*(2*Real.sqrt s) -
      df (Real.sqrt s)*(2*(1/(2*Real.sqrt s)))) / (2*Real.sqrt s)^2
  have p := norm_pos_iff.mpr hy
  have h := sq_pos_of_pos p
  have sq := Real.sqrt_sq p.le
  have reg' : ContDiffAt ℝ 2 g (‖y‖^2) :=
    (show ContDiffAt ℝ 2 f (Real.sqrt (‖y‖^2)) by rwa [sq]).comp _ (Real.contDiffAt_sqrt h.ne')
  have d1 (s : ℝ) (hs : 0 < s) : HasDerivAt g (dg s) s := by
    have d := (h1 _ (Real.sqrt_pos.mpr hs)).comp s (Real.hasDerivAt_sqrt hs.ne')
    change HasDerivAt (f ∘ Real.sqrt) (df (Real.sqrt s)/(2*Real.sqrt s)) s
    simpa only [div_eq_mul_inv,one_mul] using d
  have hs := Real.hasDerivAt_sqrt h.ne'
  have d2 := ((show HasDerivAt df (ddf (Real.sqrt (‖y‖^2))) (Real.sqrt (‖y‖^2)) by rwa [sq]).comp _ hs).div
    (hs.const_mul 2) (by simpa only [sq] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) p.ne')
  have form := laplacian_radialAffine (g := g) (dg := dg) (ddg := ddg) 0 l hy reg' d1 d2
  have eqn : (fun z : Space 3 => f ‖z‖*l z) = radialAffine g 0 l := by
    funext z; simp [radialAffine,g,Real.sqrt_sq]
  rw [eqn,form]
  dsimp only [dg,ddg]
  rw [sq]
  push_cast
  field_simp [p.ne']
  ring

theorem physical_dipole_eigenvalue (ζ : ℝ) (v : Space 3 →L[ℝ] ℝ) {y : Space 3} (hy : y ≠ 0) :
    -(Δ (fun z => dipoleFactor ζ ‖z‖ * v z)) y/2 - ζ/‖y‖*(dipoleFactor ζ ‖y‖*v y) =
      -(ζ^2/8)*(dipoleFactor ζ ‖y‖*v y) := by
  let f := dipoleFactor ζ
  have smooth : ContDiff ℝ ∞ f := by change ContDiff ℝ ∞ (fun s : ℝ => Real.exp (-ζ*s/2)); fun_prop
  have d1 (s : ℝ) (_ : 0 < s) := ((smooth.differentiable (by simp)) s).hasDerivAt
  have ds : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp smooth).2
  have d2 := (ds.differentiable (by simp) ‖y‖).hasDerivAt
  rw [laplacian_dipole_profile v hy (smooth.of_le (by simp)).contDiffAt d1 d2]
  have h := congrArg (fun t : ℝ => t*v y) (dipole_ode ζ (norm_ne_zero_iff.mpr hy))
  dsimp only [f] at *
  linear_combination h

end ThermalCrystals.Ground.FactorizedCorner
