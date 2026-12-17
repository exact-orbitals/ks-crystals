import ThermalCrystals.Ground.FrequencyBootstrapUniform
import ThermalCrystals.Ground.FrequencyCountBound
import ThermalCrystals.Ground.GaussianFrequencyDerivative
import ThermalCrystals.Ground.ChartCentre

/-!
# The frequency ceiling: the bootstrap half of (F1)

From the lower bound (8) on the derivative of the Gaussian
frequency, the count bound (9), the anchor (10) and the density ceiling, the Gaussian frequency
`N_j(r)` is bounded uniformly along a ground sequence for small `r`, the Gaussian mass doubles
with exponent `3 + 2 N_*`, and it has the polynomial lower bound `M_j(r) ≥ m r^{3 + 2 N_*}`.

The input (8) is not proved here. It is the assembly of `frequency_derivative_lower`
with the Hardy step; it enters as an explicit hypothesis in the shape

  `N_j'(r) ≥ -C √(N_j(r) + 3/2) - C r (1 + Q_j(r)/M_j(r) + ε_j(r)/M_j(r))`,

with `Q_j(r) = ∫_{B_ρ(0)} k_r(x) C_j(c + x) dx` (the count average of `FrequencyCountBound.lean`,
any `ρ ≤ 2a`) and `ε_j(r) = C₁ exp(-κ/r²) (q + cellKinetic_j)` (the error of `frequency_derivative_lower`), for every
derivative value `D` of `N_j` at `r`, eventually in `j`, for `0 < r ≤ r₁`. The tail rate must
satisfy `κ ≥ (a/96)²/2`, the exponent of the anchor lower bound (10) on the ball `B_{a/96}(c)`:
otherwise `ε_j/M_j` is not bounded and the bootstrap does not close.

* `freqCeiling_of_bootstrap`: the abstract theorem for a family of mass functions `Mf j` (no
  physics objects). With `t = log (r₀/r)`, `Y(t) = log (B₀ r³/M(r))` and
  `z = Y' + 3 = 2 (N + 3/2)`, (8)–(10) give
  `z' ≤ C e^{-t} z + C e^{-t} + C e^{-2t} (1 + t + Y)^γ`, and `frequency_bootstrap_uniform`
  bounds `z` with one constant for all `j`. Doubling and the lower bound follow by integrating
  `∂_r log M = (3 + 2N)/r`.
* `GroundSequence.freqCeiling_freq_le`: `N_j(r) ≤ 4 M_j(4r)/M_j(r) - 3/2`, the bound on the
  initial data (from `M'(r) ≤ (8/r) M(4r)`).
* `frequency_ceiling_of_derivative_lower`: the three conclusions of
  `frequency_ceiling_statement` (F1) from its hypotheses and (8). (9) comes from
  `GroundSequence.countBound_log`, (10) from `GroundSequence.Anchored.mass_lower`, the ceiling
  from `GroundSequence.countBound_mass_le_cube`, the per-cell tag kinetic bound from
  `GroundUniformTagKinetic.eventually_sequence`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## Elementary facts -/

/-- `√x ≤ 1 + x` for `x ≥ 0`. -/
lemma freqCeiling_sqrt_le {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- The radius `r₀ e^{-t}` has derivative `-r₀ e^{-t}` in `t`. -/
private lemma freqCeiling_hasDerivAt_radius (r₀ t : ℝ) :
    HasDerivAt (fun t => r₀ * Real.exp (-t)) (-(r₀ * Real.exp (-t))) t := by
  have h := ((hasDerivAt_neg t).exp).const_mul r₀
  convert h using 1
  ring

/-! ## The bootstrap for one mass function -/

/-- **The frequency bound for one mass function**, with the bound fixed before the function.
From (8), the bound of the tail term, the anchor (10), the ceiling `m r ≤ B₀ r³` and a bound on
`N(r₀)`, the frequency is bounded on `(0, r₀]`. The proof sets
`t = log (r₀/r)`, `Y(t) = log (B₀ r³/m(r))`, `z = Y' + 3 = 2 (N + 3/2)`, closed by
`frequency_bootstrap_uniform`. -/
private lemma freqCeiling_bound_single {r₀ C C' γ ρ κ m₀ B B₀ N₀ : ℝ} (hr₀ : 0 < r₀)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 < γ) (hγ2 : γ < 2) (hm₀ : 0 < m₀) (hρκ : ρ ≤ κ)
    (hB₀ : 0 < B₀) (hB : B₀ * r₀ ^ 3 ≤ B) :
    ∃ Nstar : ℝ, ∀ m τ : ℝ → ℝ,
      (∀ r, 0 < r → 0 < m r) →
      (∀ r, 0 < r → DifferentiableAt ℝ m r) →
      (∀ r, 0 < r → 0 ≤ deriv m r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (frequency m) r) →
      (∀ r, 0 < r → r ≤ r₀ → ∀ D, HasDerivAt (frequency m) D r →
        -C * Real.sqrt (frequency m r + 3 / 2)
          - C * r * (1 + (1 + Real.log (B / m r)) ^ γ + τ r) ≤ D) →
      (∀ r, 0 < r → r ≤ r₀ → τ r ≤ C' * Real.exp (-κ / r ^ 2) / m r) →
      (∀ r, 0 < r → r ≤ r₀ → m₀ * Real.exp (-ρ / r ^ 2) ≤ m r) →
      (∀ r, 0 < r → r ≤ r₀ → m r ≤ B₀ * r ^ 3) →
      frequency m r₀ ≤ N₀ →
      ∀ r, 0 < r → r ≤ r₀ → frequency m r ≤ Nstar := by
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 1 + |Real.log B - Real.log B₀ - 3 * Real.log r₀| := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = K₁ + 3 := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ,
      Cb = 2 * r₀ * C + 2 * C * r₀ ^ 2 * (1 + C' / m₀) + 2 * C * r₀ ^ 2 * K ^ γ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = |Real.log B₀ + 3 * Real.log r₀ - Real.log m₀| + |ρ| / r₀ ^ 2 := ⟨_, rfl⟩
  have hK₁1 : 1 ≤ K₁ := by
    rw [hK₁]; linarith [abs_nonneg (Real.log B - Real.log B₀ - 3 * Real.log r₀)]
  have hK0 : 0 < K := by linarith
  have hKγ : 0 ≤ K ^ γ := Real.rpow_nonneg hK0.le γ
  have hCm : 0 ≤ 1 + C' / m₀ := by have : 0 ≤ C' / m₀ := div_nonneg hC' hm₀.le; linarith
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  obtain ⟨Z, hZ⟩ := frequency_bootstrap_uniform Cb γ A (2 * |N₀| + 3) hCb0 hγ hγ2
  refine ⟨Z / 2 - 3 / 2, fun m τ hpos hdiff hderiv hNdiff h8 hτ hanc hceil hinit => ?_⟩
  -- the radius `R t = r₀ e^{-t}`
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun t => r₀ * Real.exp (-t) := ⟨_, rfl⟩
  have hRt : ∀ t, R t = r₀ * Real.exp (-t) := fun t => by rw [hR]
  have hRpos : ∀ t, 0 < R t := fun t => by rw [hRt]; exact mul_pos hr₀ (Real.exp_pos _)
  have hRle : ∀ t, 0 ≤ t → R t ≤ r₀ := fun t ht => by
    rw [hRt]
    calc r₀ * Real.exp (-t) ≤ r₀ * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) hr₀.le
      _ = r₀ := mul_one r₀
  have hRlog : ∀ t, Real.log (R t) = Real.log r₀ - t := fun t => by
    rw [hRt, Real.log_mul hr₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hRsq : ∀ t, R t ^ 2 = r₀ ^ 2 * Real.exp (-2 * t) := fun t => by
    rw [hRt, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hRd : ∀ t, HasDerivAt R (-R t) t := fun t => by
    rw [hRt, hR]; exact freqCeiling_hasDerivAt_radius r₀ t
  -- the frequency in terms of the mass
  have hMd : ∀ r, 0 < r → HasDerivAt m (deriv m r) r := fun r hr => (hdiff r hr).hasDerivAt
  have hfreq : ∀ r, 0 < r → frequency m r = r * deriv m r / (2 * m r) - 3 / 2 :=
    fun r hr => frequency_eq (hMd r hr) (hpos r hr) hr
  have hNge : ∀ r, 0 < r → -(3 / 2) ≤ frequency m r := fun r hr =>
    frequency_ge_neg_three_halves (hMd r hr) (hderiv r hr) (hpos r hr) hr
  -- the functions of the bootstrap
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℝ, z = fun t => 2 * (frequency m (R t) + 3 / 2) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : ℝ → ℝ, z' = fun t => -2 * R t * deriv (frequency m) (R t) :=
    ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ,
      Y = fun t => Real.log B₀ + 3 * (Real.log r₀ - t) - Real.log (m (R t)) := ⟨_, rfl⟩
  have hzt : ∀ t, z t = 2 * (frequency m (R t) + 3 / 2) := fun t => by rw [hz]
  have hz't : ∀ t, z' t = -2 * R t * deriv (frequency m) (R t) := fun t => by rw [hz']
  have hYt : ∀ t, Y t = Real.log B₀ + 3 * (Real.log r₀ - t) - Real.log (m (R t)) :=
    fun t => by rw [hY]
  have hz0 : ∀ t, 0 ≤ z t := fun t => by rw [hzt]; linarith [hNge (R t) (hRpos t)]
  have hzd : ∀ t, HasDerivAt z (z' t) t := by
    intro t
    have h1 : HasDerivAt (frequency m) (deriv (frequency m) (R t)) (R t) :=
      (hNdiff _ (hRpos t)).hasDerivAt
    have h2 := ((h1.comp t (hRd t)).add_const (3 / 2)).const_mul 2
    have h3 : HasDerivAt z (2 * (deriv (frequency m) (R t) * -R t)) t := by
      rw [hz]; exact h2
    convert h3 using 1
    rw [hz't]
    ring
  have hYd : ∀ t, HasDerivAt Y (z t - 3) t := by
    intro t
    have h1 := (hMd (R t) (hRpos t)).comp t (hRd t)
    have h2 := h1.log (hpos _ (hRpos t)).ne'
    have h3 : HasDerivAt (fun t => Real.log B₀ + 3 * (Real.log r₀ - t)) (3 * -1) t :=
      (((hasDerivAt_id t).const_sub (Real.log r₀)).const_mul 3).const_add _
    have h4 : HasDerivAt Y (3 * -1 - deriv m (R t) * -R t / (m ∘ R) t) t := by
      rw [hY]; exact h3.sub h2
    rw [hzt, hfreq _ (hRpos t)]
    convert h4 using 1
    have hm0 : m (R t) ≠ 0 := (hpos _ (hRpos t)).ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  have hYnn : ∀ t ≥ 0, 0 ≤ Y t := by
    intro t ht
    have hle : Real.log (m (R t)) ≤ Real.log (B₀ * R t ^ 3) :=
      Real.log_le_log (hpos _ (hRpos t)) (hceil _ (hRpos t) (hRle t ht))
    rw [Real.log_mul hB₀.ne' (pow_pos (hRpos t) 3).ne', Real.log_pow, hRlog] at hle
    rw [hYt]
    push_cast at hle
    linarith
  have hYA : ∀ t ≥ 0, Y t ≤ A * Real.exp (2 * t) := by
    intro t ht
    have hlow : Real.log (m₀ * Real.exp (-ρ / R t ^ 2)) ≤ Real.log (m (R t)) :=
      Real.log_le_log (by positivity) (hanc _ (hRpos t) (hRle t ht))
    rw [Real.log_mul hm₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hlow
    have hρR : ρ / R t ^ 2 = ρ / r₀ ^ 2 * Real.exp (2 * t) := by
      rw [hRsq, show -2 * t = -(2 * t) by ring, Real.exp_neg]
      field_simp
    have he1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hab : Real.log B₀ + 3 * Real.log r₀ - Real.log m₀ ≤
        |Real.log B₀ + 3 * Real.log r₀ - Real.log m₀| * Real.exp (2 * t) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) he1)
    have hρa : ρ / r₀ ^ 2 * Real.exp (2 * t) ≤ |ρ| / r₀ ^ 2 * Real.exp (2 * t) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_abs_self ρ) (by positivity)) (Real.exp_pos _).le
    rw [hYt, hA]
    rw [neg_div, hρR] at hlow
    nlinarith
  have hz0B : |z 0| ≤ 2 * |N₀| + 3 := by
    have hR0 : R 0 = r₀ := by rw [hRt, neg_zero, Real.exp_zero, mul_one]
    rw [abs_of_nonneg (hz0 0), hzt, hR0]
    linarith [le_abs_self N₀]
  have hineq : ∀ t ≥ 0, z' t ≤ Cb * Real.exp (-t) * z t + Cb * Real.exp (-t) +
      Cb * Real.exp (-2 * t) * (1 + t + Y t) ^ γ := by
    intro t ht
    have hr := hRpos t
    have hrr₀ := hRle t ht
    have hD : HasDerivAt (frequency m) (deriv (frequency m) (R t)) (R t) :=
      (hNdiff _ hr).hasDerivAt
    have h8' := h8 (R t) hr hrr₀ _ hD
    have hmr := hpos (R t) hr
    -- the square root
    have hsq : Real.sqrt (frequency m (R t) + 3 / 2) ≤ 1 + z t := by
      have h := freqCeiling_sqrt_le (x := frequency m (R t) + 3 / 2)
        (by linarith [hNge (R t) hr])
      rw [hzt]
      linarith [hNge (R t) hr]
    -- the tail term
    have hτb : τ (R t) ≤ C' / m₀ := by
      have hk : Real.exp (-κ / R t ^ 2) ≤ Real.exp (-ρ / R t ^ 2) := by
        apply Real.exp_le_exp.2
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hρκ (by positivity)
      calc τ (R t) ≤ C' * Real.exp (-κ / R t ^ 2) / m (R t) := hτ _ hr hrr₀
        _ ≤ C' * Real.exp (-κ / R t ^ 2) / (m₀ * Real.exp (-ρ / R t ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hanc _ hr hrr₀)
        _ ≤ C' * Real.exp (-ρ / R t ^ 2) / (m₀ * Real.exp (-ρ / R t ^ 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC') (by positivity)
        _ = C' / m₀ := by
          have : Real.exp (-ρ / R t ^ 2) ≠ 0 := (Real.exp_pos _).ne'
          field_simp
    -- the logarithm
    have hmB : m (R t) ≤ B := by
      refine (hceil _ hr hrr₀).trans (le_trans ?_ hB)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrr₀ 3) hB₀.le
    have hL1 : 1 ≤ 1 + Real.log (B / m (R t)) := by
      have := Real.log_nonneg ((one_le_div hmr).2 hmB)
      linarith
    have hY0 := hYnn t ht
    have hLle : 1 + Real.log (B / m (R t)) ≤ K * (1 + t + Y t) := by
      have hYm : Real.log (m (R t)) = Real.log B₀ + 3 * (Real.log r₀ - t) - Y t := by
        rw [hYt]; ring
      rw [Real.log_div hBpos.ne' hmr.ne', hK, hYm]
      have h1 := le_abs_self (Real.log B - Real.log B₀ - 3 * Real.log r₀)
      have h2 : 0 ≤ K₁ * t := mul_nonneg (by linarith) ht
      have h3 : 0 ≤ K₁ * Y t := mul_nonneg (by linarith) hY0
      rw [hK₁] at h2 h3 ⊢
      nlinarith
    have hLγ : (1 + Real.log (B / m (R t))) ^ γ ≤ K ^ γ * (1 + t + Y t) ^ γ := by
      rw [← Real.mul_rpow hK0.le (by linarith)]
      exact Real.rpow_le_rpow (by linarith) hLle hγ.le
    -- combine
    set E1 := Real.exp (-t) with hE1
    set E2 := Real.exp (-2 * t) with hE2
    set W := (1 + t + Y t) ^ γ with hW
    set S := Real.sqrt (frequency m (R t) + 3 / 2) with hS
    set L := (1 + Real.log (B / m (R t))) ^ γ with hL
    have hW0 : 0 ≤ W := Real.rpow_nonneg (by linarith) γ
    have hE10 : 0 ≤ E1 := (Real.exp_pos _).le
    have hE20 : 0 ≤ E2 := (Real.exp_pos _).le
    have hE21 : E2 ≤ E1 := Real.exp_le_exp.2 (by linarith)
    have hr1 : R t = r₀ * E1 := hRt t
    have hr2 : R t ^ 2 = r₀ ^ 2 * E2 := hRsq t
    have s1 : z' t ≤ 2 * R t * C * S + 2 * C * R t ^ 2 * (1 + L + τ (R t)) := by
      have := mul_le_mul_of_nonneg_left h8' (by positivity : (0 : ℝ) ≤ 2 * R t)
      rw [hz't]
      linarith
    have s2 : 2 * R t * C * S ≤ 2 * r₀ * C * E1 * (1 + z t) := by
      rw [hr1]
      have : 0 ≤ 2 * (r₀ * E1) * C := by positivity
      calc 2 * (r₀ * E1) * C * S ≤ 2 * (r₀ * E1) * C * (1 + z t) :=
            mul_le_mul_of_nonneg_left hsq this
        _ = 2 * r₀ * C * E1 * (1 + z t) := by ring
    have s3 : 2 * C * R t ^ 2 * (1 + L + τ (R t)) ≤
        2 * C * r₀ ^ 2 * E2 * (1 + C' / m₀) + 2 * C * r₀ ^ 2 * K ^ γ * E2 * W := by
      rw [hr2]
      have : 0 ≤ 2 * C * (r₀ ^ 2 * E2) := by positivity
      calc 2 * C * (r₀ ^ 2 * E2) * (1 + L + τ (R t))
          ≤ 2 * C * (r₀ ^ 2 * E2) * (1 + K ^ γ * W + C' / m₀) :=
            mul_le_mul_of_nonneg_left (by linarith) this
        _ = _ := by ring
    have s4 : 2 * C * r₀ ^ 2 * E2 * (1 + C' / m₀) ≤ 2 * C * r₀ ^ 2 * E1 * (1 + C' / m₀) := by
      have : 0 ≤ 2 * C * r₀ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hE21 this
      exact mul_le_mul_of_nonneg_right this hCm
    have p1 : 0 ≤ (2 * C * r₀ ^ 2 * (1 + C' / m₀) + 2 * C * r₀ ^ 2 * K ^ γ) * (E1 * z t) := by
      have := hz0 t
      positivity
    have p2 : 0 ≤ 2 * C * r₀ ^ 2 * K ^ γ * E1 := by positivity
    have p3 : 0 ≤ (2 * r₀ * C + 2 * C * r₀ ^ 2 * (1 + C' / m₀)) * (E2 * W) := by positivity
    rw [hCb]
    linarith
  -- conclusion
  intro r hr hrr₀
  have ht : 0 ≤ Real.log (r₀ / r) := Real.log_nonneg ((one_le_div hr).2 hrr₀)
  have hRr : R (Real.log (r₀ / r)) = r := by
    rw [hRt, Real.exp_neg, Real.exp_log (div_pos hr₀ hr)]
    field_simp
  have h := hZ z Y z' hzd hYd hYnn hineq hYA hz0B _ ht
  rw [hzt, hRr] at h
  linarith

/-! ## Doubling and the polynomial lower bound from a frequency bound -/

/-- If `N ≤ N_*` on `(0, r₀]`, then `log m(u) - (3 + 2 N_*) log u` is nonincreasing on
`(0, r₀]`: its derivative is `2 (N(u) - N_*)/u`. -/
private lemma freqCeiling_log_antitone {m : ℝ → ℝ} {r₀ Nstar : ℝ}
    (hpos : ∀ r, 0 < r → 0 < m r) (hdiff : ∀ r, 0 < r → DifferentiableAt ℝ m r)
    (hN : ∀ r, 0 < r → r ≤ r₀ → frequency m r ≤ Nstar) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ r₀) :
    Real.log (m s) - (3 + 2 * Nstar) * Real.log s ≤
      Real.log (m r) - (3 + 2 * Nstar) * Real.log r := by
  have hφ : ∀ u, 0 < u → HasDerivAt (fun u => Real.log (m u) - (3 + 2 * Nstar) * Real.log u)
      (deriv m u / m u - (3 + 2 * Nstar) * u⁻¹) u := fun u hu =>
    ((hdiff u hu).hasDerivAt.log (hpos u hu).ne').sub
      ((Real.hasDerivAt_log hu.ne').const_mul _)
  have hanti : AntitoneOn (fun u => Real.log (m u) - (3 + 2 * Nstar) * Real.log u)
      (Icc r s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r s)
    · intro u hu
      exact (hφ u (hr.trans_le hu.1)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hφ u (hr.trans hu.1)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := hr.trans hu.1
      have hmu := hpos u hu0
      rw [(hφ u hu0).deriv]
      have hf := frequency_eq (hdiff u hu0).hasDerivAt hmu hu0
      have hNu := hN u hu0 (hu.2.le.trans hs)
      have heq : deriv m u / m u - (3 + 2 * Nstar) * u⁻¹ =
          2 * (frequency m u - Nstar) / u := by
        rw [hf]
        field_simp
        ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
  exact hanti ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs

/-- **Doubling.** For a positive differentiable mass function with `N ≤ N_*` on `(0, r₀]`,
`m(s r) ≤ s^{3 + 2 N_*} m(r)` whenever `0 < r`, `1 ≤ s` and `s r ≤ r₀`. -/
theorem freqCeiling_doubling {m : ℝ → ℝ} {r₀ Nstar : ℝ}
    (hpos : ∀ r, 0 < r → 0 < m r) (hdiff : ∀ r, 0 < r → DifferentiableAt ℝ m r)
    (hN : ∀ r, 0 < r → r ≤ r₀ → frequency m r ≤ Nstar) :
    ∀ r s, 0 < r → 1 ≤ s → s * r ≤ r₀ → m (s * r) ≤ s ^ (3 + 2 * Nstar) * m r := by
  intro r s hr hs hsr
  have hs0 : 0 < s := by linarith
  have hrs : r ≤ s * r := le_mul_of_one_le_left hr.le hs
  have h := freqCeiling_log_antitone hpos hdiff hN hr hrs hsr
  have hsr0 : 0 < s * r := mul_pos hs0 hr
  have hmr := hpos r hr
  have hmsr := hpos (s * r) hsr0
  rw [Real.log_mul hs0.ne' hr.ne'] at h
  rw [← Real.log_le_log_iff hmsr (mul_pos (Real.rpow_pos_of_pos hs0 _) hmr),
    Real.log_mul (Real.rpow_pos_of_pos hs0 _).ne' hmr.ne', Real.log_rpow hs0]
  linarith

/-! ## The abstract frequency ceiling -/

/-- **Abstract frequency ceiling.** Let `Mf j` be positive differentiable mass
functions with nonnegative derivative on `(0, ∞)` and differentiable frequencies
`N_j = frequency (Mf j)` (so `N_j ≥ -3/2`). Suppose that eventually in `j`, for `0 < r ≤ r₀`,

* (8) `N_j'(r) ≥ -C √(N_j(r) + 3/2) - C r (1 + (1 + log (B / Mf j r))^γ + τ_j(r))` with
  `γ < 2`, and `τ_j(r) ≤ C' exp(-κ/r²) / Mf j r`;
* (10) `m₀ exp(-ρ/r²) ≤ Mf j r` with `ρ ≤ κ`;
* the ceiling `Mf j r ≤ B₀ r³`, with `B₀ r₀³ ≤ B`;
* the initial bound `N_j(r₀) ≤ N₀`.

Then there are `N_* ≥ 0` and `m > 0` such that eventually `N_j ≤ N_*` on `(0, r₀]`,
`Mf j (s r) ≤ s^{3 + 2 N_*} Mf j r` for `1 ≤ s`, `s r ≤ r₀`, and `m r^{3 + 2 N_*} ≤ Mf j r` on
`(0, r₀]`. The derivative of `N_j` enters only through (8), for every derivative value. -/
theorem freqCeiling_of_bootstrap {Mf τ : ℕ → ℝ → ℝ} {r₀ C C' γ ρ κ m₀ B B₀ N₀ : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 < γ) (hγ2 : γ < 2) (hm₀ : 0 < m₀)
    (hρκ : ρ ≤ κ) (hB₀ : 0 < B₀) (hB : B₀ * r₀ ^ 3 ≤ B)
    (hpos : ∀ᶠ j in atTop, ∀ r, 0 < r → 0 < Mf j r)
    (hdiff : ∀ᶠ j in atTop, ∀ r, 0 < r → DifferentiableAt ℝ (Mf j) r)
    (hderiv : ∀ᶠ j in atTop, ∀ r, 0 < r → 0 ≤ deriv (Mf j) r)
    (hNdiff : ∀ᶠ j in atTop, ∀ r, 0 < r → DifferentiableAt ℝ (frequency (Mf j)) r)
    (h8 : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ → ∀ D, HasDerivAt (frequency (Mf j)) D r →
      -C * Real.sqrt (frequency (Mf j) r + 3 / 2)
        - C * r * (1 + (1 + Real.log (B / Mf j r)) ^ γ + τ j r) ≤ D)
    (hτ : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ → τ j r ≤ C' * Real.exp (-κ / r ^ 2) / Mf j r)
    (hanchor : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ → m₀ * Real.exp (-ρ / r ^ 2) ≤ Mf j r)
    (hceil : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ → Mf j r ≤ B₀ * r ^ 3)
    (hinit : ∀ᶠ j in atTop, frequency (Mf j) r₀ ≤ N₀) :
    ∃ Nstar ≥ (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ j in atTop,
      (∀ r, 0 < r → r ≤ r₀ → frequency (Mf j) r ≤ Nstar) ∧
      (∀ r s, 0 < r → 1 ≤ s → s * r ≤ r₀ → Mf j (s * r) ≤ s ^ (3 + 2 * Nstar) * Mf j r) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ Mf j r) := by
  obtain ⟨Z, hZ⟩ := freqCeiling_bound_single (N₀ := N₀) hr₀ hC hC' hγ hγ2 hm₀ hρκ hB₀ hB
  refine ⟨max Z 0, le_max_right _ _,
    m₀ * Real.exp (-ρ / r₀ ^ 2) / r₀ ^ (3 + 2 * max Z 0), by positivity, ?_⟩
  filter_upwards [hpos, hdiff, hderiv, hNdiff, h8, hτ, hanchor, hceil, hinit] with
    j hp hd hdv hnd h8j hτj haj hcj hij
  have hN : ∀ r, 0 < r → r ≤ r₀ → frequency (Mf j) r ≤ max Z 0 := fun r hr hrr =>
    (hZ (Mf j) (τ j) hp hd hdv hnd h8j hτj haj hcj hij r hr hrr).trans (le_max_left _ _)
  have hdbl := freqCeiling_doubling hp hd hN
  refine ⟨hN, hdbl, fun r hr hrr => ?_⟩
  have h1 : 1 ≤ r₀ / r := (one_le_div hr).2 hrr
  have h2 : r₀ / r * r = r₀ := by field_simp
  have hd := hdbl r (r₀ / r) hr h1 (le_of_eq h2)
  rw [h2, Real.div_rpow hr₀.le hr.le] at hd
  have hD0 : 0 < r₀ ^ (3 + 2 * max Z 0) := Real.rpow_pos_of_pos hr₀ _
  have hDr : 0 < r ^ (3 + 2 * max Z 0) := Real.rpow_pos_of_pos hr _
  have ha := haj r₀ hr₀ le_rfl
  rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
  calc m₀ * Real.exp (-ρ / r₀ ^ 2) * r ^ (3 + 2 * max Z 0)
      ≤ Mf j r₀ * r ^ (3 + 2 * max Z 0) := mul_le_mul_of_nonneg_right ha hDr.le
    _ ≤ r₀ ^ (3 + 2 * max Z 0) / r ^ (3 + 2 * max Z 0) * Mf j r * r ^ (3 + 2 * max Z 0) :=
        mul_le_mul_of_nonneg_right hd hDr.le
    _ = Mf j r * r₀ ^ (3 + 2 * max Z 0) := by field_simp



/-! ## The physical inputs along a ground sequence -/

section Physical

variable {Λ : Lattice}

/-- The derivative of the Gaussian mass (`GroundCell.hasDerivAt_gaussMass`) is nonnegative and at
most `(8/r) M(4r)`. -/
private lemma freqCeiling_deriv_bound {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    0 ≤ ∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x) ∧
      ∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
          (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x) ≤
        8 / r * (E.gaussMass c (4 * r)).toReal := by
  have hL0 : ∀ x : Phys,
      0 ≤ (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x) := fun x => sq_nonneg _
  have hf0 : ∀ x : Phys, 0 ≤ (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x) :=
    fun x => mul_nonneg (mul_nonneg (by positivity) (gaussKernel_pos r x).le) (hL0 x)
  have hLm : Measurable fun x : Phys =>
      (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x) :=
    E.measurable_rellichDensity.comp
      ((measurable_liftId (Λ.supercell l hl)).comp (measurable_const.add measurable_id))
  have hk : Measurable fun x : Phys => gaussKernel r x := by fun_prop [gaussKernel]
  have hq : Measurable fun x : Phys => ‖x‖ ^ 2 / r ^ 3 := by fun_prop
  have hfm : AEStronglyMeasurable (fun x : Phys => (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)) volume :=
    ((hq.mul hk).mul hLm).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hlin : ∫⁻ x : Phys, ENNReal.ofReal ((‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)) ≤
      ENNReal.ofReal (8 / r) * E.gaussMass c (4 * r) := by
    rw [GroundCell.gaussMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hb := norm_gaussKernel_deriv_le hr
      (show r ∈ Ioo (r / 2) (2 * r) from ⟨by linarith, by linarith⟩) x
    rw [Real.norm_eq_abs] at hb
    have hb' : (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x ≤ 8 / r * gaussKernel (4 * r) x :=
      (le_abs_self _).trans hb
    have hLe : ENNReal.ofReal ((Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)) =
        (Λ.supercell l hl).lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x) :=
      E.ofReal_lift_rellichDensity (c + x)
    have h8r : (0 : ℝ) ≤ 8 / r := by positivity
    calc ENNReal.ofReal ((‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
          (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x))
        ≤ ENNReal.ofReal (8 / r * gaussKernel (4 * r) x *
          (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb' (hL0 x))
      _ = ENNReal.ofReal (8 / r) * (ENNReal.ofReal (gaussKernel (4 * r) x) *
          (Λ.supercell l hl).lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg h8r (gaussKernel_pos _ x).le),
            ENNReal.ofReal_mul h8r, hLe, mul_assoc]
  calc _ ≤ (ENNReal.ofReal (8 / r) * E.gaussMass c (4 * r)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (E.gaussMass_lt_top c (by positivity)).ne) hlin
    _ = 8 / r * (E.gaussMass c (4 * r)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

variable {M : NeutralMotif Λ}

/-- **Initial data.** The Gaussian frequency is at most `4 M_j(4r)/M_j(r) - 3/2`, since
`M_j'(r) ≤ (8/r) M_j(4r)`. -/
theorem GroundSequence.freqCeiling_freq_le (G : GroundSequence M) (c : Phys) (j : ℕ) {r : ℝ}
    (hr : 0 < r) : G.freq c j r ≤ 4 * G.mass c j (4 * r) / G.mass c j r - 3 / 2 := by
  have hD := (G.ensemble j).hasDerivAt_gaussMass c hr
  have hpos := G.mass_pos c j hr
  have hb := freqCeiling_deriv_bound (G.ensemble j) c hr
  have hf := frequency_eq hD hpos hr
  have hfr : G.freq c j r =
      frequency (fun s => ((G.ensemble j).gaussMass c s).toReal) r := rfl
  have hm : ((G.ensemble j).gaussMass c r).toReal = G.mass c j r := rfl
  have hm4 : ((G.ensemble j).gaussMass c (4 * r)).toReal = G.mass c j (4 * r) := rfl
  rw [hfr, hf]
  simp only [hm]
  rw [hm4] at hb
  set D := ∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
    (Λ.supercell (G.size j) (G.size_pos j)).lift (fun y => ‖(G.ensemble j).column y‖ ^ 2) (c + x)
  have h1 : r * D ≤ 8 * G.mass c j (4 * r) := by
    have := mul_le_mul_of_nonneg_left hb.2 hr.le
    rwa [show r * (8 / r * G.mass c j (4 * r)) = 8 * G.mass c j (4 * r) by field_simp] at this
  have h2 : r * D / (2 * G.mass c j r) ≤ 8 * G.mass c j (4 * r) / (2 * G.mass c j r) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : 8 * G.mass c j (4 * r) / (2 * G.mass c j r) =
      4 * G.mass c j (4 * r) / G.mass c j r := by
    field_simp
    ring
  linarith

/-- **(F1) from (8).** Along a ground sequence anchored in `B_{a/96}(c)`, the lower bound
(8) on the derivative of the Gaussian frequency gives a uniform frequency ceiling `N_*`,
doubling `M_j(s r) ≤ s^{3 + 2 N_*} M_j(r)` and the polynomial lower bound
`M_j(r) ≥ m r^{3 + 2 N_*}`, eventually in `j` and for `r ≤ r₀`. These are the three
conclusions of `frequency_ceiling_statement`.

Hypothesis (8): eventually in `j`, for `0 < r ≤ r₁` and every derivative value `D` of
`G.freq c j` at `r`,
`D ≥ -C √(N_j(r) + 3/2) - C r (1 + Q_j(r)/M_j(r) + C₁ e^{-κ/r²} (q + cellKinetic_j)/M_j(r))`,
with `Q_j(r) = ∫_{B_ρ(0)} k_r(x) C_j(c + x) dx`, `ρ ≤ 2a`, and the tail rate `κ ≥ (a/96)²/2`.
The separation hypothesis and `0 < a` are not used by this step (they are used in proving (8)). -/
theorem frequency_ceiling_of_derivative_lower {Λ : Lattice} (M : NeutralMotif Λ)
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    (c : Phys) (a : ℝ) (_ha : 0 < a) (_hsep : ChartSeparated M c a)
    (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) {ρ : ℝ} (hρa : ρ ≤ 2 * a)
    (h8 : ∃ C ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ κ ≥ (a / 96) ^ 2 / 2, ∃ r₁ > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₁ → ∀ D : ℝ, HasDerivAt (G.freq c j) D r →
        -C * Real.sqrt (G.freq c j r + 3 / 2)
          - C * r * (1 + (∫ x in ball (0 : Phys) ρ,
                gaussKernel r x * (G.ensemble j).chartCount c a (c + x)) / G.mass c j r
            + C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) / G.mass c j r)
          ≤ D) :
    ∃ Nstar ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ j in atTop,
      (∀ r, 0 < r → r ≤ r₀ → G.freq c j r ≤ Nstar) ∧
      (∀ r s, 0 < r → 1 ≤ s → s * r ≤ r₀ →
        G.mass c j (s * r) ≤ s ^ (3 + 2 * Nstar) * G.mass c j r) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ G.mass c j r) := by
  obtain ⟨C, hC, C₁, hC₁, κ, hκ, r₁, hr₁, h8⟩ := h8
  obtain ⟨Bc, hBc, hceil⟩ := G.countBound_mass_le_cube hH
  obtain ⟨m₀, hm₀, hlow⟩ := hanc.mass_lower
  obtain ⟨Cq, hCq, hcount⟩ := G.countBound_log hmom hρa
  obtain ⟨Kt, hKt⟩ := hT.eventually_sequence G
  obtain ⟨ρa, hρa_def⟩ : ∃ ρa : ℝ, ρa = (a / 96) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = Bc * (2 * Real.pi) ^ (3 / 2 : ℝ) + 1 := ⟨_, rfl⟩
  have hB₀pos : 0 < B₀ := by rw [hB₀]; positivity
  have hlow' : ∀ᶠ j in atTop, ∀ r, 0 < r → m₀ * Real.exp (-ρa / r ^ 2) ≤ G.mass c j r :=
    hlow.mono fun j hj r hr => by
      have h := hj r hr
      rwa [show -((a / 96) ^ 2) / (2 * r ^ 2) = -ρa / r ^ 2 by rw [hρa_def]; ring] at h
  have hceil' : ∀ᶠ j in atTop, ∀ r, 0 < r → G.mass c j r ≤ B₀ * r ^ 3 :=
    hceil.mono fun j hj r hr => by
      have h := hj c r hr
      have h3 : 0 < r ^ 3 := pow_pos hr 3
      rw [hB₀]
      nlinarith
  have hfr : ∀ j r, G.freq c j r = frequency (G.mass c j) r := fun _ _ => rfl
  -- the hypotheses of the abstract theorem
  have hpos : ∀ᶠ j in atTop, ∀ r, 0 < r → 0 < G.mass c j r :=
    Eventually.of_forall fun j r hr => G.mass_pos c j hr
  have hdiff : ∀ᶠ j in atTop, ∀ r, 0 < r → DifferentiableAt ℝ (G.mass c j) r :=
    Eventually.of_forall fun j r hr => ((G.ensemble j).hasDerivAt_gaussMass c hr).differentiableAt
  have hderiv : ∀ᶠ j in atTop, ∀ r, 0 < r → 0 ≤ deriv (G.mass c j) r :=
    Eventually.of_forall fun j r hr => by
      have h := ((G.ensemble j).hasDerivAt_gaussMass c hr).deriv
      have h' : deriv (G.mass c j) r =
          deriv (fun s => ((G.ensemble j).gaussMass c s).toReal) r := rfl
      rw [h', h]
      exact (freqCeiling_deriv_bound (G.ensemble j) c hr).1
  have hNdiff : ∀ᶠ j in atTop, ∀ r, 0 < r → DifferentiableAt ℝ (frequency (G.mass c j)) r :=
    Eventually.of_forall fun j r hr => by
      obtain ⟨D, hD, -⟩ := (G.ensemble j).hasDerivAt_frequency_gaussMass c hr
      exact hD.differentiableAt
  have h8' : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₁ → ∀ D,
      HasDerivAt (frequency (G.mass c j)) D r →
      -(C * (1 + Cq)) * Real.sqrt (frequency (G.mass c j) r + 3 / 2)
        - C * (1 + Cq) * r * (1 + (1 + Real.log (max 1 (B₀ * r₁ ^ 3) / G.mass c j r)) ^ (8 / 5 : ℝ)
          + C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) / G.mass c j r)
        ≤ D := by
    filter_upwards [h8, hceil'] with j h8j hcj r hr hrr D hD
    have hm := G.mass_pos c j hr
    have hmB : G.mass c j r ≤ max 1 (B₀ * r₁ ^ 3) :=
      (hcj r hr).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrr 3)
        hB₀pos.le).trans (le_max_right _ _))
    have hq := hcount j c r hr _ hmB (le_max_left _ _)
    have hX0 : 0 ≤ (1 + Real.log (max 1 (B₀ * r₁ ^ 3) / G.mass c j r)) ^ (8 / 5 : ℝ) := by
      have := Real.log_nonneg ((one_le_div hm).2 hmB)
      exact Real.rpow_nonneg (by linarith) _
    have hτ0 : 0 ≤ C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) /
        G.mass c j r := by
      have := (G.ensemble j).cellKinetic_nonneg
      positivity
    have hS0 : 0 ≤ Real.sqrt (frequency (G.mass c j) r + 3 / 2) := Real.sqrt_nonneg _
    have h := h8j r hr hrr D hD
    rw [hfr] at h
    have hCr : 0 ≤ C * r := mul_nonneg hC hr.le
    have e1 : 0 ≤ C * Cq * Real.sqrt (frequency (G.mass c j) r + 3 / 2) := by positivity
    have e2 := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left hq 1)
      (C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) / G.mass c j r)) hCr
    have e3 : 0 ≤ C * r * ((1 + Real.log (max 1 (B₀ * r₁ ^ 3) / G.mass c j r)) ^ (8 / 5 : ℝ)
        + Cq + Cq * (C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) /
          G.mass c j r)) := by positivity
    linarith
  have hτ : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₁ →
      C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) / G.mass c j r ≤
        C₁ * (M.q + max Kt 0) * Real.exp (-κ / r ^ 2) / G.mass c j r := by
    filter_upwards [hKt] with j hj r hr _
    have hm := G.mass_pos c j hr
    refine div_le_div_of_nonneg_right ?_ hm.le
    have he : 0 ≤ C₁ * Real.exp (-κ / r ^ 2) := by positivity
    calc C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic)
        ≤ C₁ * Real.exp (-κ / r ^ 2) * (M.q + max Kt 0) :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_left Kt 0]) he
      _ = C₁ * (M.q + max Kt 0) * Real.exp (-κ / r ^ 2) := by ring
  have hanchor : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₁ →
      m₀ * Real.exp (-ρa / r ^ 2) ≤ G.mass c j r :=
    hlow'.mono fun j hj r hr _ => hj r hr
  have hceil'' : ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₁ → G.mass c j r ≤ B₀ * r ^ 3 :=
    hceil'.mono fun j hj r hr _ => hj r hr
  have hinit : ∀ᶠ j in atTop, frequency (G.mass c j) r₁ ≤
      4 * (B₀ * (4 * r₁) ^ 3) / (m₀ * Real.exp (-ρa / r₁ ^ 2)) - 3 / 2 := by
    filter_upwards [hceil', hlow'] with j hcj hlj
    have h := G.freqCeiling_freq_le c j hr₁
    rw [hfr] at h
    have hm := G.mass_pos c j hr₁
    have h4 := hcj (4 * r₁) (by positivity)
    have hl := hlj r₁ hr₁
    have h1 : 4 * G.mass c j (4 * r₁) / G.mass c j r₁ ≤ 4 * (B₀ * (4 * r₁) ^ 3) / G.mass c j r₁ :=
      div_le_div_of_nonneg_right (by linarith) hm.le
    have h2 : 4 * (B₀ * (4 * r₁) ^ 3) / G.mass c j r₁ ≤
        4 * (B₀ * (4 * r₁) ^ 3) / (m₀ * Real.exp (-ρa / r₁ ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    linarith
  have hC' : 0 ≤ C₁ * (M.q + max Kt 0) :=
    mul_nonneg hC₁ (add_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  have hρκ : ρa ≤ κ := by rw [hρa_def]; exact hκ
  obtain ⟨Nstar, hNstar, m, hm, hev⟩ := freqCeiling_of_bootstrap (Mf := G.mass c)
    (τ := fun j r => C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) /
      G.mass c j r)
    hr₁ (mul_nonneg hC (by linarith)) hC' (by norm_num) (by norm_num) hm₀ hρκ hB₀pos
    (le_max_right 1 _) hpos hdiff hderiv hNdiff h8' hτ hanchor hceil'' hinit
  exact ⟨Nstar, hNstar, r₁, hr₁, m, hm, hev⟩

end Physical

end ThermalCrystals.Ground
