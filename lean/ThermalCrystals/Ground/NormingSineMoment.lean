import ThermalCrystals.Ground.NormingSineKernel
import ThermalCrystals.Ground.WaveSmoother
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Compact-time sine moments of the wave filter and its first resolvent quotient -/

noncomputable section
open MeasureTheory Set Polynomial
open scoped Polynomial
namespace ThermalCrystals.Ground

/-- The normalized polynomial density on the time interval used in the wave smoother. -/
def normingTimePolynomial : ℝ[X] := C waveProfileMass⁻¹ * (1-X^2)^6

private def cosMoment (p : ℝ[X]) (s : ℝ) : ℝ :=
  ∫ a in (-1:ℝ)..1, p.eval a * Real.cos (a*s)

private def sinMoment (p : ℝ[X]) (s : ℝ) : ℝ :=
  ∫ a in (-1:ℝ)..1, p.eval a * Real.sin (a*s)

/-- Compact-time average against the actual sine kernel, including spectral zero. -/
def normingSineMoment (p : ℝ[X]) (τ ρ : ℝ) : ℝ :=
  ∫ a in (-1:ℝ)..1, p.eval a * normingSineKernel (a*τ) ρ

private theorem cosMoment_parts (p : ℝ[X]) (s : ℝ)
    (left : p.eval (-1) = 0) (right : p.eval 1 = 0) :
    s * cosMoment p s = -sinMoment p.derivative s := by
  have d (a : ℝ) : HasDerivAt (fun a : ℝ => a*s) s a := by
    simpa using (hasDerivAt_id a).mul_const s
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1:ℝ)) (b := 1) (fun x _ => p.hasDerivAt x) (fun x _ => (d x).sin)
    (p.derivative.continuous.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [right,left,zero_mul,sub_zero,zero_sub] at ibp
  calc _ = ∫ a in (-1:ℝ)..1, p.eval a * (Real.cos (a*s)*s) := by
            rw [cosMoment,← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun _ _ => by ring
       _ = _ := ibp

private theorem sinMoment_parts (p : ℝ[X]) (s : ℝ)
    (left : p.eval (-1) = 0) (right : p.eval 1 = 0) :
    s * sinMoment p s = cosMoment p.derivative s := by
  have d (a : ℝ) : HasDerivAt (fun a : ℝ => a*s) s a := by
    simpa using (hasDerivAt_id a).mul_const s
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1:ℝ)) (b := 1) (fun x _ => p.hasDerivAt x) (fun x _ => (d x).cos)
    (p.derivative.continuous.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [right,left,zero_mul,sub_zero,zero_sub] at ibp
  have neg : -(s*sinMoment p s) = -cosMoment p.derivative s := by
    calc _ = ∫ a in (-1:ℝ)..1, p.eval a * (-Real.sin (a*s)*s) := by
              rw [sinMoment,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_neg]
              exact intervalIntegral.integral_congr fun _ _ => by ring
         _ = _ := ibp
  exact neg_inj.mp neg

private theorem timePolynomial_cosMoment (s : ℝ) : cosMoment normingTimePolynomial s = waveSmoother s := by
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le (by norm_num)] at ha
  simp [normingTimePolynomial,waveProfile,abs_le.mpr ha,div_eq_inv_mul]

private theorem timePolynomial_boundary {a : ℝ} (ha : a = -1 ∨ a = 1) :
    normingTimePolynomial.eval a = 0 ∧ normingTimePolynomial.derivative.eval a = 0 ∧
    normingTimePolynomial.derivative.derivative.eval a = 0 := by
  rcases ha with rfl | rfl <;>
    norm_num [normingTimePolynomial,Polynomial.derivative_mul,Polynomial.derivative_pow,
      Polynomial.derivative_sub]

private theorem normingSineMoment_eq (p : ℝ[X]) (τ ρ : ℝ) :
    normingSineMoment p τ ρ = Real.sqrt ρ * sinMoment p (τ/Real.sqrt ρ) := by
  rw [sinMoment,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro a _
  simp only [normingSineKernel,mul_div_assoc]
  ring

/-- Both filters used as physical form vectors have compact-time sine representations. -/
theorem normingSineMoment_filters {τ : ℝ} (hτ : 0 < τ) (ρ : ℝ) :
    waveFilter τ ρ = -τ⁻¹ * normingSineMoment normingTimePolynomial.derivative τ ρ ∧
    waveFilter τ ρ / ρ = (τ^3)⁻¹ *
      normingSineMoment normingTimePolynomial.derivative.derivative.derivative τ ρ := by
  by_cases hp : 0 < ρ
  · let s := τ / Real.sqrt ρ
    have hl := timePolynomial_boundary (a := -1) (Or.inl rfl)
    have hr := timePolynomial_boundary (a := 1) (Or.inr rfl)
    have first := cosMoment_parts normingTimePolynomial s hl.1 hr.1
    have second := sinMoment_parts normingTimePolynomial.derivative s hl.2.1 hr.2.1
    have third := cosMoment_parts normingTimePolynomial.derivative.derivative s hl.2.2 hr.2.2
    have allThree : s^3 * cosMoment normingTimePolynomial s =
        sinMoment normingTimePolynomial.derivative.derivative.derivative s := by
      linear_combination s^2 * first - s * second - third
    rw [timePolynomial_cosMoment] at first allThree
    simp only [waveFilter,if_pos hp,normingSineMoment_eq]
    have hs := (Real.sqrt_pos.mpr hp).ne'
    have sq := Real.sq_sqrt hp.le
    dsimp [s] at first allThree
    constructor
    · field_simp [hτ.ne',hs] at first ⊢
      linarith
    · field_simp [hτ.ne',hp.ne',hs] at allThree ⊢
      linear_combination (norm := ring_nf) allThree + (sinMoment normingTimePolynomial.derivative.derivative.derivative (τ/Real.sqrt ρ) * Real.sqrt ρ) * sq
  · simp [waveFilter,hp,normingSineMoment_eq,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp)]

end ThermalCrystals.Ground
