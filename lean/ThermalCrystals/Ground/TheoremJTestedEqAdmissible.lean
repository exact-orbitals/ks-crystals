import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TheoremJTestedEqPlateau

/-! # Admissible tests of the tested two-tag equation

A test `Θ` fixed by the smooth two-hole mask at scale `δ` vanishes wherever a spectator
comes within `2δ` of either centre. Together with membership in the form domain at some
scale, this puts `Θ` in the form domain at every scale up to `δ`. -/

noncomputable section
open MeasureTheory

namespace ThermalCrystals.Ground
open PhysicalBoundary

variable {S : Lattice} {n : ℕ} {c R : Cell}

/-- A vector fixed by the smooth mask at scale `δ` lives where the sharp symbol at scale
`δ` is one: every spectator is at distance at least `2δ` from both centres. -/
theorem twoHoleSymbol_eq_one_of_smoothMask_fixed {δ : ℝ} (hδ : 0 < δ) {Θ : ColumnSpace' S n}
    (hfix : twoHoleSmoothMask S n c R δ Θ = Θ) :
    ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → twoHoleSymbol c R δ n p = 1 := by
  have h := twoHoleSmoothMask_coe S n c R δ Θ
  rw [hfix] at h
  filter_upwards [h] with p hp hne
  rcases twoHoleSymbol_mem c R δ n p with h0 | h1
  · exfalso
    rw [twoHoleSmooth_eq_zero hδ h0] at hp
    simp only [Complex.ofReal_zero, zero_mul] at hp
    exact hne hp
  · exact h1

/-- A vector fixed by the smooth mask at scale `δ` lives in the hole support at every
scale `δ' ≤ δ`. -/
theorem mem_twoHoleSupport_of_smoothMask_fixed {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ' ≤ δ)
    {Θ : ColumnSpace' S n} (hfix : twoHoleSmoothMask S n c R δ Θ = Θ) :
    ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → p ∈ twoHoleSupport c R δ' n := by
  filter_upwards [twoHoleSymbol_eq_one_of_smoothMask_fixed hδ hfix] with p hp hne
  have h1 := hp hne
  have hmem : p ∈ twoHoleSupport c R δ n := by
    by_contra hn
    simp [twoHoleSymbol, Set.indicator_of_notMem hn] at h1
  exact twoHoleSupport_anti hδ' n hmem

/-- **Admissible tests.** A mask-fixed vector in the form domain at some scale is in the form
domain at every scale up to the mask scale. -/
theorem TwoHoleFormDomain.of_smoothMask_fixed {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ' ≤ δ)
    {Θ : ColumnSpace' S n} (hfix : twoHoleSmoothMask S n c R δ Θ = Θ)
    (hD : ∃ δ₁ : ℝ, 0 < δ₁ ∧ TwoHoleFormDomain c R δ₁ Θ) : TwoHoleFormDomain c R δ' Θ := by
  obtain ⟨δ₁, -, hD⟩ := hD
  exact hD.of_symbol hδ' (twoHoleSymbol_eq_one_of_smoothMask_fixed hδ hfix)

end ThermalCrystals.Ground
