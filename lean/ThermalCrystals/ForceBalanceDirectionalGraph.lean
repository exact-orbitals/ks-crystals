module

public import ThermalCrystals.ForceBalanceGradientPair
public import ThermalCrystals.SmoothMultiplierKinetic

/-! # Mixed second derivatives in two electrons -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}

/-- The first derivatives of an `H²` function are in `H¹`. -/
theorem first_memH1 (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (a : Fin 3) : sectorMemH1 S (WeightedDerivatives.first S u i a) := by
  intro s
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by linarith [sectorSymbol_nonneg S n]) (sq_nonneg _)) _ (hu s)
  intro n
  rw [first_coefficient S u hu.memH1]
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← mul_assoc, sq (1+2*sectorSymbol S n)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by linarith [sectorSymbol_nonneg S n])
  linarith [momentum_sq_le S n i a]

/-- Twice the squared norm of a mixed second derivative in the electrons `i` and `k` is at most
the sum of the squared norms of the pure second derivatives. -/
theorem mixed_graph_bound (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i k : Fin N) (a b : Fin 3) :
    2*‖WeightedDerivatives.first S (WeightedDerivatives.first S u k b) i a‖^2 ≤
      ‖WeightedDerivatives.second S u i a‖^2 + ‖WeightedDerivatives.second S u k b‖^2 := by
  have left := (hasSum_norm_sectorCoeff_sq S (WeightedDerivatives.first S (WeightedDerivatives.first S u k b) i a)).mul_left 2
  have right := (hasSum_norm_sectorCoeff_sq S (WeightedDerivatives.second S u i a)).add (hasSum_norm_sectorCoeff_sq S (WeightedDerivatives.second S u k b))
  apply hasSum_le _ left right
  intro ⟨s,n⟩
  simp only [first_coefficient S _ (first_memH1 S u hu k b),first_coefficient S u hu.memH1,
    SmoothMultiplier.second_coefficient S u hu,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith only [mul_nonneg (sq_nonneg (S.momentum 0 (n i) a ^2 - S.momentum 0 (n k) b ^2)) (sq_nonneg ‖sectorCoeff S u s n‖)]

end ThermalCrystals.ForceBalance
