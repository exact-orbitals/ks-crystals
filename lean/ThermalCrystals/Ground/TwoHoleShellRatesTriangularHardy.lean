import ThermalCrystals.Ground.TwoHoleShellRatesRadialContraction
import ThermalCrystals.Ground.HilbertHardyWeak
import ThermalCrystals.Ground.HilbertHardyIntegral

/-! # Shell rates: triangular inversion and weighted Hardy bounds for every jet word -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates

theorem stirling1_succ_zero : ∀ j : ℕ, stirling1 (j + 1) 0 = 0
  | 0 => by simp [stirling1]
  | j + 1 => by
      show -((j + 1 : ℕ) : ℤ) * stirling1 (j + 1) 0 = 0
      rw [stirling1_succ_zero j]
      ring

/-- Triangular inversion of the Stirling system, with constants fixed before the data. -/
theorem stirling_inversion (j : ℕ) (hj : 1 ≤ j) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ a b : ℕ → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      (∀ m, 1 ≤ m → m ≤ j →
        a m ≤ b m + ∑ i ∈ Finset.range m, |((stirling1 m i : ℤ) : ℝ)| * a i) →
      a j ≤ A * ∑ i ∈ Finset.Icc 1 j, b i := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hIH : ∀ m, m < j → ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : ℕ → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
        (∀ m', 1 ≤ m' → m' ≤ m →
          a m' ≤ b m' + ∑ i ∈ Finset.range m', |((stirling1 m' i : ℤ) : ℝ)| * a i) →
        1 ≤ m → a m ≤ A * ∑ i ∈ Finset.Icc 1 m, b i := by
      intro m hm
      by_cases h1 : 1 ≤ m
      · obtain ⟨A, hA, h⟩ := ih m hm h1
        exact ⟨A, hA, fun a b ha hb hr _ => h a b ha hb hr⟩
      · exact ⟨0, le_rfl, fun _ _ _ _ _ h => absurd h h1⟩
    choose A hA hbound using hIH
    let A' : ℕ → ℝ := fun m => if h : m < j then A m h else 0
    refine ⟨1 + ∑ i ∈ Finset.range j, |((stirling1 j i : ℤ) : ℝ)| * A' i, ?_, ?_⟩
    · have : 0 ≤ ∑ i ∈ Finset.range j, |((stirling1 j i : ℤ) : ℝ)| * A' i :=
        Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) (by
          simp only [A', Finset.mem_range.mp hi, ↓reduceDIte]; exact hA i _)
      linarith
    intro a b ha hb hr
    have hS : 0 ≤ ∑ i ∈ Finset.Icc 1 j, b i := Finset.sum_nonneg fun i _ => hb i
    have hbj : b j ≤ ∑ i ∈ Finset.Icc 1 j, b i :=
      Finset.single_le_sum (fun i _ => hb i) (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)
    have hterm : ∀ i ∈ Finset.range j, |((stirling1 j i : ℤ) : ℝ)| * a i ≤
        (|((stirling1 j i : ℤ) : ℝ)| * A' i) * ∑ i ∈ Finset.Icc 1 j, b i := by
      intro i hi
      have hij := Finset.mem_range.mp hi
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp [stirling1_succ_zero]
      · have hai : a i ≤ A' i * ∑ k ∈ Finset.Icc 1 j, b k := by
          have h := hbound i hij a b ha hb (fun m' h1 h2 => hr m' h1 (by omega)) hi1
          simp only [A', hij, ↓reduceDIte]
          refine h.trans (mul_le_mul_of_nonneg_left ?_ (hA i hij))
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc le_rfl hij.le) (fun k _ _ => hb k)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hai (abs_nonneg _)
    calc a j ≤ b j + ∑ i ∈ Finset.range j, |((stirling1 j i : ℤ) : ℝ)| * a i := hr j hj le_rfl
      _ ≤ (∑ i ∈ Finset.Icc 1 j, b i) +
          ∑ i ∈ Finset.range j, (|((stirling1 j i : ℤ) : ℝ)| * A' i) *
            ∑ i ∈ Finset.Icc 1 j, b i := add_le_add hbj (Finset.sum_le_sum hterm)
      _ = _ := by rw [← Finset.sum_mul]; ring

section Hardy

/-- The weight attached to a word of length `i` in the order-`p` Hardy chain. -/
def hardyWeight (p i : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x‖ ^ (-(2 * ((p - i : ℕ) : ℝ)))

end Hardy

end ThermalCrystals.Ground.ShellRates
