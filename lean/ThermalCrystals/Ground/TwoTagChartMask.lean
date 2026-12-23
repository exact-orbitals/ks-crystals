module

public import ThermalCrystals.Ground.TwoTagChartColumn
public import ThermalCrystals.Ground.TwoHoleMask

/-! # The padded spectator mask on the two-tag chart -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground

/-- The narrower exterior cutoff of radius `2δ` is supported where the exterior cutoff
of radius `δ` has reached one. This identity holds for every spectator configuration. -/
theorem twoHoleSmooth_padded_mul (c R : Cell) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (p : TwoColumnIndex n) :
    twoHoleSmooth c R (2*δ) n p * twoHoleSmooth c R δ n p = twoHoleSmooth c R (2*δ) n p := by
  by_cases h : p ∈ twoHoleSupport c R (2*δ) n
  · have one := twoHoleSmooth_eq_one (c := c) (R := R) hδ (p := p) (by simp [twoHoleSymbol,h])
    rw [one,mul_one]
  · have zero := twoHoleSmooth_eq_zero (c := c) (R := R) (show 0 < 2*δ by positivity) (p := p) (by simp [twoHoleSymbol,h])
    simp [zero]

/-- The wider masked state has the support condition of the two-hole exterior form. -/
theorem twoHoleSmoothMask_exterior (S : Lattice) (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0 < δ)
    (v : ColumnSpace' S n) : ∀ᵐ p ∂twoTagColumnMeasure S n, p ∉ twoHoleSupport c R δ n →
      twoHoleSmoothMask S n c R δ v p = 0 := by
  filter_upwards [twoHoleSmoothMask_coe S n c R δ v] with p e hp
  rw [e,twoHoleSmooth_eq_zero hδ (p := p) (by simp [twoHoleSymbol,hp]),Complex.ofReal_zero,zero_mul]

end ThermalCrystals.Ground
