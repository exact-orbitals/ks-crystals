import ThermalCrystals.Ground.OneHoleP4YoungPayment

/-! # Quartic Gauss absorption after the two spatial tests -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground

/-- Scalar part of the quartic Gauss estimate. For an electronic field,
`Q` is the spatial fourth moment, `B` is its density-weighted version,
and `I` is the fourth-field-weighted spatial Dirichlet cost.
The first test comes from differentiated Poisson, the second from
Gauss. This does not identify a particle gradient with a spatial one. -/
theorem p4_gauss_of_two_tests {Q B I n u v : ℝ}
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hI : 0 ≤ I) (hn : 0 < n)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hEll : I ≤ u * Real.sqrt (B*I))
    (hDiv : n * Q ≤ Real.sqrt (B*Q) + v * Real.sqrt (I*Q)) :
    Q ≤ ((1+u*v)/n)^2 * B := by
  have hS : Real.sqrt I ≤ u * Real.sqrt B := by
    rcases hI.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero]
      positivity
    · rw [Real.sqrt_mul hB] at hEll
      have ht : Real.sqrt I * Real.sqrt I ≤ (u*Real.sqrt B)*Real.sqrt I := by
        rw [Real.mul_self_sqrt hI]
        simpa only [mul_assoc] using hEll
      exact le_of_mul_le_mul_right ht (Real.sqrt_pos.2 h)
  rcases hQ.eq_or_lt with hq | hq
  · rw [← hq]
    positivity
  have htest : (n * Real.sqrt Q) * Real.sqrt Q ≤
      ((1+u*v) * Real.sqrt B) * Real.sqrt Q := by
    calc
      _ = n * Q := by rw [mul_assoc, Real.mul_self_sqrt hQ]
      _ ≤ _ := by
        rw [Real.sqrt_mul hB, Real.sqrt_mul hI] at hDiv
        have hvg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hv) (Real.sqrt_nonneg Q)
        linarith only [hDiv, hvg]
  have hq' := le_of_mul_le_mul_right htest (Real.sqrt_pos.2 hq)
  have hs : Real.sqrt Q ≤ ((1+u*v)/n) * Real.sqrt B := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn).mpr
    calc
      Real.sqrt Q * n = n * Real.sqrt Q := mul_comm _ _
      _ ≤ (1 + u*v) * Real.sqrt B := hq'
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg Q) hs 2
  simpa only [mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt hB] using hp

/-- Absorb the small fourth-power term after exchanging the spatial and
ground-law integrals. Both spatial integrals use the same probability
normalization. This theorem does not supply the two physical tests. -/
theorem p4_gauss_absorb_mixture {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (ν : Measure Z) [IsProbabilityMeasure ν] (μ : Measure Ω) [SFinite μ]
    (F N : Z → Ω → ℝ)
    (hF : Integrable (Function.uncurry F) (ν.prod μ))
    (hN : Integrable (Function.uncurry N) (ν.prod μ))
    (G H : ℝ) (hG : 0 ≤ G) (hH : 0 ≤ H) :
    (∀ q, (∫ z, F z q ∂ν) ≤ G * ∫ z, N z q ∂ν) →
    (∀ z, (∫ q, N z q ∂μ) ≤ (1/(2*(1+G))) * (∫ q, F z q ∂μ) + H) →
    (∫ z, ∫ q, F z q ∂μ ∂ν) ≤ 2*G*H := by
  intro hconfig hcentre
  let ε := 1/(2*(1+G))
  let Q := ∫ z, ∫ q, F z q ∂μ ∂ν
  let B := ∫ z, ∫ q, N z q ∂μ ∂ν
  have hQ : Q ≤ G*B := by
    have h := integral_mono hF.swap.integral_prod_left ((hN.swap.integral_prod_left).const_mul G) hconfig
    rw [integral_const_mul] at h
    change (∫ q, ∫ z, F z q ∂ν ∂μ) ≤ G*(∫ q, ∫ z, N z q ∂ν ∂μ) at h
    rw [← integral_integral_swap hF, ← integral_integral_swap hN] at h
    exact h
  have hB : B ≤ ε*Q+H := by
    have h := integral_mono hN.integral_prod_left ((hF.integral_prod_left.const_mul ε).add
      (integrable_const H)) hcentre
    let rhs : Z → ℝ := (fun z => ε * ∫ q, F z q ∂μ) + (fun _ => H)
    change B ≤ ∫ z, rhs z ∂ν at h
    have he : (∫ z, rhs z ∂ν) =
        (∫ z, ε * ∫ q, F z q ∂μ ∂ν) + ∫ _ : Z, H ∂ν :=
      integral_add (hF.integral_prod_left.const_mul ε) (integrable_const H)
    rw [he, integral_const_mul, integral_const] at h
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h
  have hhalf : G*ε ≤ 1/2 := by
    dsimp [ε]
    have hp : 0 < 2*(1+G) := by linarith
    rw [mul_one_div, div_le_iff₀ hp]
    linarith
  have hQI := hQ.trans (mul_le_mul_of_nonneg_left hB hG)
  by_cases h0 : 0 ≤ Q
  · have hh := mul_le_mul_of_nonneg_right hhalf h0
    nlinarith only [hQI, hh]
  · have hGH : 0 ≤ G*H := mul_nonneg hG hH
    linarith

end ThermalCrystals.Ground
