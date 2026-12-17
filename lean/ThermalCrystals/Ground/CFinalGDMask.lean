import ThermalCrystals.Ground.OneHoleStatements

/-!
# The hole masks are antitone in the radius

`holeFactor c δ` (zero on the `δ` box, one outside the `2δ` box) decreases pointwise as `δ`
grows. Every mask in GD and Theorem J is a spectator product of such factors, so a mask at a
larger radius is dominated by one at a smaller radius with constant `1`, the only comparison
uniform in the number of spectators. This is the exact transfer between the incoming mask `δ`,
the retained radius `ρ` and the Theorem J scale `δ'`.

* `holeFactor_eq_one_of_ne_zero` (exact absorption: `holeFactor c t = 1` wherever
  `holeFactor c u ≠ 0`, when `64 t² ≤ 40 u²`), `holeFactor_mul_eq_of_le`.
-/

noncomputable section

open Set

namespace ThermalCrystals.Ground

/-- **Exact absorption.** Where the factor at radius `u` is nonzero, the factor at any radius
`t > 0` with `64 t² ≤ 40 u²` is one. -/
theorem holeFactor_eq_one_of_ne_zero (c : Cell) {t u : ℝ} (ht : 0 < t)
    (htu : 64 * t ^ 2 ≤ 40 * u ^ 2) (θ : Cell) (hu : holeFactor c u θ ≠ 0) :
    holeFactor c t θ = 1 := by
  have hbox : holeBox c u θ ≠ 1 := by
    intro h; apply hu; rw [holeFactor, h, mul_one, Real.cos_pi_div_two]
  obtain ⟨i, hi⟩ : ∃ i, holeCoord u (θ i - c i) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hbox (Finset.prod_eq_one fun i _ => hall i)
  have hgt : 40 * u ^ 2 < circleSinSq (θ i - c i) := by
    by_contra hle
    push Not at hle
    apply hi
    unfold holeCoord
    apply holeStep_of_le
    rcases eq_or_ne u 0 with h0 | h0
    · simp [h0]
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hzero : holeBox c t θ = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold holeCoord
    apply holeStep_of_ge
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [holeFactor, hzero, mul_zero, Real.cos_zero]

/-- Product form of the absorption: `holeFactor c u · holeFactor c t = holeFactor c u`. -/
theorem holeFactor_mul_eq_of_le (c : Cell) {t u : ℝ} (ht : 0 < t)
    (htu : 64 * t ^ 2 ≤ 40 * u ^ 2) (θ : Cell) :
    holeFactor c u θ * holeFactor c t θ = holeFactor c u θ := by
  by_cases h : holeFactor c u θ = 0
  · rw [h, zero_mul]
  · rw [holeFactor_eq_one_of_ne_zero c ht htu θ h, mul_one]

end ThermalCrystals.Ground
