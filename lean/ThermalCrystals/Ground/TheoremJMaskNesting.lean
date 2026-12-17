import ThermalCrystals.Ground.TwoHoleMask

/-!
# Theorem J glue: nesting of smooth two-hole masks

The smooth two-hole mask at scale `a` vanishes unless every spectator is at distance at least
`2a` from both centres, and the mask at scale `b` equals one once every spectator is at distance
at least `4b`. So for `2b ≤ a` the outer mask absorbs the inner one: `J_a J_b = J_a`. With
`a = 32δ/l` and `b = 8δ/l` this puts the norming mask inside the plateau of the `J₀`.

* `twoHoleSmooth_mul_of_le`: `J_a(p) J_b(p) = J_a(p)` pointwise.
-/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground

theorem twoHoleSmooth_eq_one_of_le {c R : Cell} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2 * b ≤ a) {n : ℕ} {p : ColumnIndex' n} (hp : twoHoleSmooth c R a n p ≠ 0) :
    twoHoleSmooth c R b n p = 1 := by
  have hs : twoHoleSymbol c R a n p = 1 := by
    rcases twoHoleSymbol_mem c R a n p with h0 | h1
    · exact absurd (twoHoleSmooth_eq_zero ha h0) hp
    · exact h1
  have hmem : p ∈ twoHoleSupport c R a n := by
    by_contra hn
    simp [twoHoleSymbol, hn] at hs
  refine twoHoleSmooth_eq_one hb ?_
  simp [twoHoleSymbol, twoHoleSupport_le_of_le h hmem]
where
  twoHoleSupport_le_of_le {a b : ℝ} (h : 2 * b ≤ a) {p : ColumnIndex' n}
      (hp : p ∈ twoHoleSupport c R a n) : p ∈ twoHoleSupport c R (2 * b) n := fun i =>
    ⟨(mul_le_mul_of_nonneg_left h (by norm_num)).trans (hp i).1,
      (mul_le_mul_of_nonneg_left h (by norm_num)).trans (hp i).2⟩

theorem twoHoleSmooth_mul_of_le {c R : Cell} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2 * b ≤ a) {n : ℕ} (p : ColumnIndex' n) :
    twoHoleSmooth c R a n p * twoHoleSmooth c R b n p = twoHoleSmooth c R a n p := by
  by_cases hp : twoHoleSmooth c R a n p = 0
  · rw [hp, zero_mul]
  · rw [twoHoleSmooth_eq_one_of_le ha hb h hp, mul_one]

end ThermalCrystals.Ground
