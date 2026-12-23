module

public import ThermalCrystals.CountIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The entropy of postselection -/

@[expose] public noncomputable section
open MeasureTheory Set

namespace ThermalCrystals.Interacting

/-- The entropy term `-p log p` of the postselected mass `p`, averaged over the radius, is
absorbed by the gain `g K² p`. The probability of a high count in the outer ball enters with the
factor `K⁻³`, and the constants do not depend on `K`. -/
theorem upper_transition_postselection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : Ω → ℝ}
    (hp : Integrable p μ) (hent : Integrable (fun x => Real.negMulLog (p x)) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ p x)
    {K g β C E c s capped upper : ℝ} (hK : 1 ≤ K)
    (hg : 0 < g) (hβ : 0 < β) (hE : 0 ≤ E) (hs : s ≤ 2)
    (cover : (3/4 : ℝ) * capped ≤ ∫ x, p x ∂μ)
    (post : g*K^2 * (∫ x, p x ∂μ) ≤
      (∫ x, Real.negMulLog (p x) ∂μ) / β + C/K * upper +
      E*K^2 * Real.exp (-c * K^s)) :
    capped ≤ (8*C/(3*g)) / K^3 * upper +
      (8/(3*g) * (1/β + E)) * Real.exp (-min c (β*g/2) * K^s) := by
  let a := β*g*K^2/2
  let d := min c (β*g/2)
  have Kpos : 0 < K := zero_lt_one.trans_le hK
  have ent : (∫ x, Real.negMulLog (p x) ∂μ) ≤
      a * (∫ x, p x ∂μ) + Real.exp (-a-1) := by
    have bound := integral_mono_ae hent ((hp.const_mul a).add (integrable_const (Real.exp (-a-1))))
      (hn.mono fun x hx => by
        change Real.negMulLog (p x) ≤ a * p x + Real.exp (-a-1)
        simpa only [Real.negMulLog_eq_neg] using entropyTangent hx a)
    simp only [Pi.add_apply] at bound
    rw [integral_add (hp.const_mul a) (integrable_const _), integral_const_mul] at bound
    simpa using bound
  have hpow : K^s ≤ K^(2 : ℕ) := by simpa using Real.rpow_le_rpow_of_exponent_le hK hs
  have a_big : d * K^s ≤ a := by
    calc
      _ ≤ (β*g/2)*K^s := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg Kpos.le _)
      _ ≤ (β*g/2)*K^2 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by dsimp [a]; ring
  have hdecay : Real.exp (-a-1) ≤ Real.exp (-d*K^s) := Real.exp_le_exp.mpr (by linarith)
  have hrate : Real.exp (-c*K^s) ≤ Real.exp (-d*K^s) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg Kpos.le _)
  have hent' := div_le_div_of_nonneg_right (ent.trans (add_le_add le_rfl hdecay)) hβ.le
  have err := mul_le_mul_of_nonneg_left hrate (mul_nonneg hE (sq_nonneg K))
  have loss : Real.exp (-d*K^s) ≤ K^2 * Real.exp (-d*K^s) :=
    le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ hK)
  have paid : (3*g/8)*K^2*capped ≤ C/K * upper + K^2*(1/β + E)*Real.exp (-d*K^s) := by
    have u := mul_le_mul_of_nonneg_left cover (show 0 ≤ (g/2)*K^2 by positivity)
    dsimp only [a] at hent'
    have entPay : g*K^2/2 * (∫ x, p x ∂μ) ≤ C/K * upper +
        Real.exp (-d*K^s) / β + E*K^2 * Real.exp (-d*K^s) := by
      rw [add_div, show β*g*K^2/2 * (∫ x, p x ∂μ) / β =
        g*K^2/2 * (∫ x, p x ∂μ) from by field_simp] at hent'
      linarith only [post, hent', err]
    have v := div_le_div_of_nonneg_right loss hβ.le
    simp only [div_eq_mul_inv] at v entPay u ⊢
    linarith only [u, entPay, v]
  have factor : 0 < (3*g/8)*K^2 := by positivity
  apply (le_of_mul_le_mul_left _ factor)
  apply paid.trans_eq
  change _ = (3*g/8)*K^2 * ((8*C/(3*g))/K^3 * upper + (8/(3*g) * (1/β+E))*Real.exp (-d*K^s))
  field_simp

end ThermalCrystals.Interacting
