module

public import ThermalCrystals.Ground.TwoTagExteriorTest

/-! # Squared product tests for weighted exterior spectator masks -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier ForceBalance ColumnRegularity

/-- Multiplication by any real configuration weight leaves the ordinary narrow/wide
padding identity intact, including weights that change sign. -/
theorem weighted_twoHoleSmooth_padded (c R : Cell) {δ : ℝ} (hδ : 0<δ) (n : ℕ)
    (g : Rep n) (h : SectorConfig n → ℝ)
    (shape : ∀ q, g q = twoHoleSmoothRep n c R (2*δ) q * h q) (p : TwoColumnIndex n) :
    g p.2.2.2 * twoHoleSmooth c R δ n p = g p.2.2.2 := by
  rw [shape]
  change (twoHoleSmooth c R (2*δ) n p * h p.2.2.2)*_ = _
  rw [mul_right_comm,twoHoleSmooth_padded_mul c R hδ]
  rfl

theorem columnMult_mask_eq (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) (g : Rep n)
    (pad : ∀ p : TwoColumnIndex n, g p.2.2.2 * twoHoleSmooth c R δ n p = g p.2.2.2) (w : ColumnSpace' S n) :
    twoHoleColumnMult S g (twoHoleSmoothMask S n c R δ w) = twoHoleColumnMult S g w := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae g (twoHoleSmoothMask S n c R δ w),twoHoleSmoothMask_coe S n c R δ w,
    twoHoleColumnMult_ae g w] with p a b e
  rw [a,b,e,←mul_assoc,←Complex.ofReal_mul,pad]

end ThermalCrystals.Ground
