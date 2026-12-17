import Mathlib

/-! # The radial and dipole coefficients of the factorized degree-six corner -/

noncomputable section
namespace ThermalCrystals.Ground.FactorizedCorner

def leading (n : ℕ) : ℝ := (n:ℝ)⁻¹

def quartic (n : ℕ) : ℝ := leading n/(2*(n+2))

def quintic (n : ℕ) (Z κ : ℝ) : ℝ := -2*(leading n*κ+Z*quartic n)/(5*(n+3))

def radialFactor (n : ℕ) (Z κ r : ℝ) : ℝ := quartic n*r^4 + quintic n Z κ*r^5

def dipoleFactor (ζ s : ℝ) : ℝ := Real.exp (-ζ*s/2)

def correction (n : ℕ) (ζ r s : ℝ) : ℝ := ζ*(leading n*r^2*s^3/18 - s^5/360)

/-- The radial X operator applied to the two fixed powers. The degree-two and degree-three
coefficients agree with (35), and the degree-four spectator term is retained exactly. -/
theorem radial_coefficients (n : ℕ) (Z κ r : ℝ) (hr : r ≠ 0) :
    -(4*(n+2:ℝ)*quartic n*r^2 + 5*(n+3:ℝ)*quintic n Z κ*r^3)/2 -
      (Z/r)*radialFactor n Z κ r =
      -leading n*r^2 + leading n*κ*r^3 - Z*quintic n Z κ*r^4 := by
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  have h3 : (n:ℝ)+3 ≠ 0 := by positivity
  unfold radialFactor quintic quartic
  field_simp [h2,h3,hr]
  ring

/-- The dipole correction has exactly one source term. Its two cubic s terms
cancel because cₘ=1/n on the lower harmonic n=2m+1. -/
theorem correction_coefficients {n : ℕ} (hn : 0 < n) (ζ r s : ℝ) :
    -ζ/2*((leading n/18)*(2*n*s^3+18*r^2*s) - 40*s^3/360) =
      -leading n*ζ*r^2*s/2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold leading
  field_simp [hn']
  ring

/-- The degree-one radial eigenfunction in the y-slot includes the physical Coulomb pole. -/
theorem dipole_ode (ζ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    -(deriv (deriv (dipoleFactor ζ)) s + (4/s)*deriv (dipoleFactor ζ) s)/2 -
      ζ/s*dipoleFactor ζ s = -(ζ^2/8)*dipoleFactor ζ s := by
  have d (s : ℝ) : HasDerivAt (dipoleFactor ζ) ((-ζ/2)*dipoleFactor ζ s) s := by
    change HasDerivAt (fun t : ℝ => Real.exp (-ζ*t/2)) ((-ζ/2)*Real.exp (-ζ*s/2)) s
    have h := (((hasDerivAt_id s).const_mul (-ζ)).div_const 2).exp
    simpa [dipoleFactor,mul_comm,div_eq_mul_inv,mul_left_comm,mul_assoc] using h
  have eqn : deriv (dipoleFactor ζ) = fun t => (-ζ/2)*dipoleFactor ζ t := funext fun t => (d t).deriv
  rw [eqn,((d s).const_mul (-ζ/2)).deriv]
  field_simp [hs]
  ring

end ThermalCrystals.Ground.FactorizedCorner
