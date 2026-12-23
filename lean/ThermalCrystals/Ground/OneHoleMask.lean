module

public import ThermalCrystals.Ground.TaggedColumn
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The one-hole spectator mask

For a centre `c` and radius parameter `δ`, `oneHoleSymbol` is one exactly when every
spectator has periodic supercell distance at least `2 * δ` from `c`. The metric on `Cell` is
the quotient metric on the torus, so no further unfolding of the periodic distance is needed.
`oneHoleMask` is the corresponding bounded multiplication operator on the tagged column fibre.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

/-- Configurations retained by the one-hole mask. -/
def oneHoleSupport (c : Cell) (δ : ℝ) (n : ℕ) : Set (ColumnIndex n) :=
  {p | ∀ i, 2 * δ ≤ dist c (p.2.2 i).1}

/-- The real zero-one symbol of the one-hole mask. -/
def oneHoleSymbol (c : Cell) (δ : ℝ) (n : ℕ) : ColumnIndex n → ℝ :=
  (oneHoleSupport c δ n).indicator 1

/-- The one-hole symbol as a complex multiplier. -/
def oneHoleComplexSymbol (c : Cell) (δ : ℝ) (n : ℕ) : ColumnIndex n → ℂ :=
  fun p => (oneHoleSymbol c δ n p : ℂ)

theorem measurableSet_oneHoleSupport (c : Cell) (δ : ℝ) (n : ℕ) :
    MeasurableSet (oneHoleSupport c δ n) := by
  have hdist (i : Fin n) : Measurable fun p : ColumnIndex n => dist c (p.2.2 i).1 :=
    measurable_const.dist
      (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  rw [show oneHoleSupport c δ n = ⋂ i, {p | 2 * δ ≤ dist c (p.2.2 i).1} by
    ext p
    simp [oneHoleSupport]]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hdist i)

theorem measurable_oneHoleSymbol (c : Cell) (δ : ℝ) (n : ℕ) :
    Measurable (oneHoleSymbol c δ n) :=
  measurable_const.indicator (measurableSet_oneHoleSupport c δ n)

theorem measurable_oneHoleComplexSymbol (c : Cell) (δ : ℝ) (n : ℕ) :
    Measurable (oneHoleComplexSymbol c δ n) :=
  Complex.measurable_ofReal.comp (measurable_oneHoleSymbol c δ n)

theorem norm_oneHoleComplexSymbol_le (c : Cell) (δ : ℝ) (n : ℕ) (p : ColumnIndex n) :
    ‖oneHoleComplexSymbol c δ n p‖ ≤ 1 := by
  by_cases hp : p ∈ oneHoleSupport c δ n <;>
    simp [oneHoleComplexSymbol, oneHoleSymbol, hp]

theorem memLp_oneHoleComplexSymbol (S : Lattice) (c : Cell) (δ : ℝ) (n : ℕ) :
    MemLp (oneHoleComplexSymbol c δ n) ∞ (columnMeasure S n) :=
  memLp_top_of_bound (measurable_oneHoleComplexSymbol c δ n).aestronglyMeasurable 1
    (ae_of_all _ (norm_oneHoleComplexSymbol_le c δ n))

/-- Multiplication by the indicator that no spectator lies within `2 * δ` of `c`. -/
def oneHoleMask (S : Lattice) (n : ℕ) (c : Cell) (δ : ℝ) :
    ColumnSpace S n →L[ℂ] ColumnSpace S n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (columnMeasure S n) ∞ 2 2
    ((memLp_oneHoleComplexSymbol S c δ n).toLp _)

theorem oneHoleMask_coe (S : Lattice) (n : ℕ) (c : Cell) (δ : ℝ) (u : ColumnSpace S n) :
    oneHoleMask S n c δ u =ᵐ[columnMeasure S n]
      fun p => oneHoleComplexSymbol c δ n p * u p := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((memLp_oneHoleComplexSymbol S c δ n).toLp _) u
  filter_upwards [h, (memLp_oneHoleComplexSymbol S c δ n).coeFn_toLp] with p hp hsp
  rw [show (oneHoleMask S n c δ u) p =
    ((ContinuousLinearMap.mul ℂ ℂ)
      (((memLp_oneHoleComplexSymbol S c δ n).toLp _) p)) (u p) from hp]
  rw [hsp]
  rfl

/-- The one-hole mask is a contraction. -/
theorem norm_oneHoleMask_le (S : Lattice) (n : ℕ) (c : Cell) (δ : ℝ) :
    ‖oneHoleMask S n c δ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [oneHoleMask_coe S n c δ u] with p hp
  rw [hp, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_oneHoleComplexSymbol_le c δ n p)
    (norm_nonneg (u p))).trans_eq (one_mul _)

theorem oneHoleSupport_anti (c : Cell) {δ ε : ℝ} (hδε : δ ≤ ε) (n : ℕ) :
    oneHoleSupport c ε n ⊆ oneHoleSupport c δ n := by
  intro p hp i
  exact (mul_le_mul_of_nonneg_left hδε (by norm_num : (0 : ℝ) ≤ 2)).trans (hp i)

end ThermalCrystals.Ground
