import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Gauge and flux of the mean and dipole Coulomb radial equations -/

noncomputable section
open Set Filter
open scoped Topology
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The projected equation
p″ + (2/s)p′ − d(d+1)p/s² + (2ζ/s)p = −2q, on the open physical ray.
The two derivative fields are representatives of the original radial derivative tower. -/
structure ProjectedCoulombODE (d : ℕ) (ζ R : ℝ) (p dp ddp q : ℝ → H) : Prop where
  first : ∀ s ∈ Ioo 0 R, HasDerivAt p (dp s) s
  second : ∀ s ∈ Ioo 0 R, HasDerivAt dp (ddp s) s
  equation : ∀ s ∈ Ioo 0 R,
    ddp s = (((d:ℝ)*(d+1)/s^2)-2*ζ/s) • p s - (2/s) • dp s - (2:ℝ) • q s

def meanGaugedProfile (ζ : ℝ) (p : ℝ → H) (s : ℝ) := Real.exp (ζ*s) • p s

def meanGaugedDerivative (ζ : ℝ) (p dp : ℝ → H) (s : ℝ) :=
  Real.exp (ζ*s) • (dp s + ζ • p s)

def meanCoulombFlux (ζ : ℝ) (p dp : ℝ → H) (s : ℝ) :=
  (s^2 * Real.exp (-ζ*s)) • (dp s + ζ • p s)

def dipoleGaugedProfile (ζ : ℝ) (p : ℝ → H) (s : ℝ) := (Real.exp (ζ*s/2)/s) • p s

def dipoleGaugedDerivative (ζ : ℝ) (p dp : ℝ → H) (s : ℝ) :=
  (Real.exp (ζ*s/2)/s) • dp s + (Real.exp (ζ*s/2)*(ζ/(2*s)-1/s^2)) • p s

def dipoleCoulombFlux (ζ : ℝ) (p dp : ℝ → H) (s : ℝ) :=
  Real.exp (-ζ*s/2) • (s^3 • dp s + (ζ*s^3/2 - s^2) • p s)

private theorem exp_der (k s : ℝ) : HasDerivAt (fun t => Real.exp (k*t)) (k*Real.exp (k*s)) s := by
  simpa [mul_comm] using ((hasDerivAt_id s).const_mul k).exp

private theorem exp_half_der (k s : ℝ) : HasDerivAt (fun t => Real.exp (k*t/2)) ((k/2)*Real.exp (k*s/2)) s := by
  simpa only [show (fun t : ℝ => k/2*t) = (fun t => k*t/2) by funext; ring,
    show k/2*s = k*s/2 by ring] using exp_der (k/2) s

private theorem exp_bg (x : ℝ) : Real.exp (-2*x) = (Real.exp x)⁻¹^2 := by
  rw [show -2*x = -(x+x) by ring,Real.exp_neg,Real.exp_add,mul_inv_rev,pow_two]

private theorem exp_half_bg (ζ s : ℝ) :
    Real.exp (-ζ*s) = (Real.exp (ζ*s/2))⁻¹^2 := by
  simpa only [show -2*(ζ*s/2) = -ζ*s by ring] using exp_bg (ζ*s/2)

theorem meanGaugedProfile_hasDerivAt {p dp : ℝ → H} {s : ℝ} (ζ : ℝ) (hp : HasDerivAt p (dp s) s) :
    HasDerivAt (meanGaugedProfile ζ p) (meanGaugedDerivative ζ p dp s) s := by
  apply ((exp_der ζ s).smul hp).congr_deriv
  unfold meanGaugedDerivative
  module

theorem dipoleGaugedProfile_hasDerivAt {p dp : ℝ → H} {s : ℝ} (ζ : ℝ) (hs : 0 < s) (hp : HasDerivAt p (dp s) s) :
    HasDerivAt (dipoleGaugedProfile ζ p) (dipoleGaugedDerivative ζ p dp s) s := by
  apply (((exp_half_der ζ s).div (hasDerivAt_id s) hs.ne').smul hp).congr_deriv
  unfold dipoleGaugedDerivative
  simp only [Pi.div_apply,id_eq]
  have nz := hs.ne'
  match_scalars <;> field_simp

theorem meanCoulombFlux_eq_weight (ζ : ℝ) (p dp : ℝ → H) (s : ℝ) :
    meanCoulombFlux ζ p dp s = (s^2*Real.exp (-2*ζ*s)) • meanGaugedDerivative ζ p dp s := by
  rw [show -2*ζ*s = -2*(ζ*s) by ring,exp_bg]
  simp only [meanCoulombFlux,meanGaugedDerivative,smul_smul,neg_mul,Real.exp_neg]
  congr 1
  field_simp

theorem dipoleCoulombFlux_eq_weight (ζ : ℝ) (p dp : ℝ → H) {s : ℝ} (hs : 0 < s) :
    dipoleCoulombFlux ζ p dp s = (s^4*Real.exp (-ζ*s)) • dipoleGaugedDerivative ζ p dp s := by
  simp only [dipoleCoulombFlux,dipoleGaugedDerivative,exp_half_bg,
    show -ζ*s/2 = -(ζ*s/2) by ring,Real.exp_neg]
  match_scalars <;> field_simp

/-- The exact mean flux equation follows from the unweighted Coulomb equation. -/
theorem ProjectedCoulombODE.mean_flux {ζ R : ℝ} {p dp ddp q : ℝ → H}
    (h : ProjectedCoulombODE 0 ζ R p dp ddp q) {s : ℝ} (hs : s ∈ Ioo 0 R) :
    HasDerivAt (meanCoulombFlux ζ p dp)
      ((-2*s^2*Real.exp (-ζ*s)) • q s -
        (ζ^2*s^2*Real.exp (-2*ζ*s)) • meanGaugedProfile ζ p s) s := by
  have ds := ((hasDerivAt_id s).pow 2).mul (exp_der (-ζ) s)
  have dV := (h.second s hs).add ((h.first s hs).const_smul ζ)
  apply (ds.smul dV).congr_deriv
  unfold meanGaugedProfile
  rw [show -2*ζ*s = -2*(ζ*s) by ring,exp_bg]
  rw [h.equation s hs]
  simp only [Nat.cast_zero,zero_mul,zero_div,zero_sub,neg_mul,Real.exp_neg]
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,id_eq,mul_one]
  have nz := hs.1.ne'
  match_scalars <;> field_simp <;> ring

/-- The dipole angular momentum term cancels exactly against differentiating its solid
factor s. The remaining zeroth-order coefficient is ζ²/4. -/
theorem ProjectedCoulombODE.dipole_flux {ζ R : ℝ} {p dp ddp q : ℝ → H}
    (h : ProjectedCoulombODE 1 ζ R p dp ddp q) {s : ℝ} (hs : s ∈ Ioo 0 R) :
    HasDerivAt (dipoleCoulombFlux ζ p dp)
      ((-2*s^3*Real.exp (-ζ*s/2)) • q s -
       (ζ^2/4*s^4*Real.exp (-ζ*s)) • dipoleGaugedProfile ζ p s) s := by
  have s₃ := (hasDerivAt_id s).pow 3
  have s₂ := (hasDerivAt_id s).pow 2
  have dV := (s₃.smul (h.second s hs)).add ((((s₃.const_mul ζ).div_const 2).sub s₂).smul (h.first s hs))
  apply ((exp_half_der (-ζ) s).smul dV).congr_deriv
  unfold dipoleGaugedProfile
  rw [h.equation s hs]
  simp only [Nat.cast_one,exp_half_bg,show -ζ*s/2 = -(ζ*s/2) by ring,Real.exp_neg]
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,id_eq,one_mul,mul_one]
  rw [show (id ^ 3 • dp) s = s^3 • dp s from rfl,
    show (((fun x => ζ * x^3/2) - id^2) • p) s = (ζ*s^3/2-s^2) • p s from rfl]
  have nz := hs.1.ne'
  match_scalars <;> field_simp <;> ring

end ThermalCrystals.Ground
