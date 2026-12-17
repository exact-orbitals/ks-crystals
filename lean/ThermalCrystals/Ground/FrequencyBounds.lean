import ThermalCrystals.Ground.FrequencyCeilingAssembly
import ThermalCrystals.Ground.FrequencyDerivativeLower

/-!
# The frequency bounds (F1)–(F5) and the anchor

`FrequencyCeilingAssembly` derives (F1)–(F5) and the anchor from the single input
`FrequencyDerivativeLowerInput`, the first conjunct of `frequency_derivative_lower` with the explicit tail rate
`exp (-(a / 48) ^ 2 / 4 / r ^ 2)`. `FrequencyDerivativeLower` proves `frequency_derivative_lower` with that rate
(`frequency_derivative_lower`). This file discharges the input and states the six results
without it.

* `frequencyDerivativeLowerInput_holds : FrequencyDerivativeLowerInput`.
* `frequency_ceiling` (F1), `limit_frequency` (F2), `frequency_form_lower` (F3),
  `count_ball` (F4), `pole_moment` (F5): the bodies of the statements
  `frequency_ceiling_statement`, `limit_frequency_statement`, `frequency_form_lower_statement`,
  `count_ball_statement` and `pole_moment_statement`, with the physical data as binders.
* `anchor : AnchorConclusion`, the body of `anchor_statement`.

The anchor tail rate `κ ≥ (a/96)²/2` is discharged in
`frequency_derivative_h8` (`FrequencyCeilingAssembly`): the chart Gaussian scale gives
`(a/48)²/4 ≥ (a/96)²/2`, so no `κ` premise remains.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- **`frequency_derivative_lower` (1) with the explicit rate**: the first conjunct of `frequency_derivative_lower`. -/
theorem frequencyDerivativeLowerInput_holds : FrequencyDerivativeLowerInput := by
  intro χ₀ hχ₀
  obtain ⟨C, hC, h⟩ := frequency_derivative_lower χ₀ hχ₀
  refine ⟨C, hC, fun {Λ} {a} ha => ?_⟩
  obtain ⟨C₁, hC₁, L₀, h'⟩ := h ha
  refine ⟨C₁, hC₁, L₀, ?_⟩
  intro l hl hL M E c hsep r hr hra
  exact (h' l hl hL E c hsep r hr hra).1

/-- **(F1), `frequency_ceiling_statement`**: along an anchored ground sequence at a separated
centre the frequency is eventually bounded, the Gaussian mass doubles at a polynomial rate and is
bounded below by `m r^(3 + 2 N*)`. -/
theorem frequency_ceiling {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ Nstar ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ j in atTop,
      (∀ r, 0 < r → r ≤ r₀ → G.freq c j r ≤ Nstar) ∧
      (∀ r s, 0 < r → 1 ≤ s → s * r ≤ r₀ →
        G.mass c j (s * r) ≤ s ^ (3 + 2 * Nstar) * G.mass c j r) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ G.mass c j r) :=
  frequency_ceiling_of_input frequencyDerivativeLowerInput_holds M hmom hH hT c a ha hsep G hanc

/-- **`anchor_statement`**: along a ground sequence with a uniform limit `n`, every
physical ball has positive limit mass and is an anchor of the sequence. -/
theorem anchor : AnchorConclusion :=
  anchor_of_input frequencyDerivativeLowerInput_holds

/-- **(F2), `limit_frequency_statement`**: the limit density has a frequency limit `ℓ ≥ 0` at
`c` and the Gaussian mass ratios converge to `b ^ (3 + 2ℓ)`. -/
theorem limit_frequency {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96))
    (n : Cell → ℝ) (hn : TendstoUniformly G.density n atTop) :
    ∃ ℓ ≥ (0 : ℝ), Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ) ∧
      ∀ b > (0 : ℝ), Tendsto (fun r => densityGaussMass Λ n c (b * r) / densityGaussMass Λ n c r)
        (𝓝[>] 0) (𝓝 (b ^ (3 + 2 * ℓ))) :=
  limit_frequency_of_input frequencyDerivativeLowerInput_holds M hmom hH hT c a ha hsep G hanc
    n hn

/-- **(F3), `frequency_form_lower_statement`**: the shifted-form term on the ball of aperture `A`
bounds the derivative of the frequency from below, up to `C + C t (1 + |log t|)^{8/5}`. -/
theorem frequency_form_lower {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ K ≥ (0 : ℝ), ∀ A > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ → ∀ D : ℝ, HasDerivAt (G.freq c j) D t →
        κ * t / G.mass c j t *
            (∫ x in ball (0 : Phys) (A * t), (G.ensemble j).shiftedStress c a K (c + x))
          - C - C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ D :=
  frequency_form_lower_of_input frequencyDerivativeLowerInput_holds M hmom hH hT c a ha hsep G
    hanc

/-- **(F4), `count_ball_statement`**: the chart count on the ball of aperture `A` is at most
`C (1 + |log t|)^{8/5}` times the Gaussian mass. -/
theorem count_ball {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ A > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ →
      ∫ x in ball (0 : Phys) (A * t), (G.ensemble j).chartCount c a (c + x) ≤
        C * (1 + |Real.log t|) ^ (8 / 5 : ℝ) * G.mass c j t :=
  count_ball_of_input frequencyDerivativeLowerInput_holds M hmom hH hT c a ha hsep G hanc

/-- **(F5), `pole_moment_statement`**: `r J_j(r) ≤ C M_j(r)`. -/
theorem pole_moment {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ →
      r * (∫ x : Phys, gaussKernel r x *
          (G.ensemble j).rellichDensity
            (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖) ≤
        C * G.mass c j r :=
  pole_moment_of_input frequencyDerivativeLowerInput_holds M hmom hH hT c a ha hsep G hanc

end ThermalCrystals.Ground
