module

public import ThermalCrystals.CellSobolev
public import ThermalCrystals.InverseCompactProducts

/-! For `r > 3/2` the products `f̄ g` of functions in a ball of `H¹` form a compact set in `L^t`,
where `t = r/(r-1)` is dual to `r`. Each factor is taken in `L^{2t}`, and `2t < 6`. -/

open MeasureTheory
open scoped ENNReal NNReal
@[expose] public noncomputable section
namespace ThermalCrystals.SpectralLimit

/-- The exponent `r/(r-1)` dual to `r`. -/
abbrev productTestExponent (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r / (r - 1))

/-- Twice the dual exponent, the exponent of each factor of a product. -/
abbrev orbitalTestExponent (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * (r / (r - 1)))

/-- For `r > 3/2`, twice the dual exponent lies strictly between `2` and `6`. -/
theorem dual_factor_range {r : ℝ} (hr : 3/2 < r) :
    2 < 2 * (r / (r - 1)) ∧ 2 * (r / (r - 1)) < 6 := by
  have h : 0 < r - 1 := by linarith
  have hlo : 1 < r / (r - 1) := (lt_div_iff₀ h).2 (by linarith)
  have hhi : r / (r - 1) < 3 := (div_lt_iff₀ h).2 (by linarith)
  constructor <;> linarith

/-- Hölder's inequality applies to these exponents, which are all at least one. -/
theorem dual_product_exponents {r : ℝ} (hr : 3/2 < r) :
    ENNReal.HolderTriple (orbitalTestExponent r) (orbitalTestExponent r) (productTestExponent r) ∧
    Fact (1 ≤ orbitalTestExponent r) ∧ Fact (1 ≤ productTestExponent r) := by
  let t := r / (r - 1)
  have ht : 1 < t := (lt_div_iff₀ (by linarith : 0 < r - 1)).2 (by linarith)
  have h : Real.HolderTriple (2*t) (2*t) t :=
    ⟨by field_simp [show t ≠ 0 by linarith]; ring, by linarith, by linarith⟩
  exact ⟨h.ennrealOfReal, ⟨ENNReal.one_le_ofReal.mpr (by change 1 ≤ 2*t; linarith)⟩,
    ⟨ENNReal.one_le_ofReal.mpr ht.le⟩⟩

private theorem subcritical_moment {q : ℝ} (hq : 2 < q) (h6 : q < 6) (C : ℝ) :
    ∃ B : ℝ≥0, ∀ f : Cell → ℂ, MemH1 f → fourierEnergy f ≤ C →
      eLpNorm f (ENNReal.ofReal q) μcell ≤ B := by
  let M := max 1 (Real.sqrt C)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨D, hD, hb⟩ := SubcriticalCell.uniform_eLpNorm_le_mul q hq h6
  refine ⟨(D*M).toNNReal, fun f hf he => ?_⟩
  apply hb M hM f hf
  by_cases hC : 0 ≤ C
  · refine he.trans ?_
    calc
      C = (Real.sqrt C)^2 := (Real.sq_sqrt hC).symm
      _ ≤ M^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  · exact he.trans ((lt_of_not_ge hC).le.trans (sq_nonneg M))

/-- A function in `H¹` of the cell is in `L^q` for `2 < q < 6`. -/
theorem memLp_of_memH1_subcritical {q : ℝ} (hq : 2 < q) (h6 : q < 6)
    {f : Cell → ℂ} (hf : MemH1 f) : MemLp f (ENNReal.ofReal q) μcell := by
  obtain ⟨B,hB⟩ := subcritical_moment hq h6 (fourierEnergy f)
  exact (hB f hf le_rfl).trans_lt ENNReal.coe_lt_top

/-- A ball of `H¹` is compact in `L^q` for `2 < q < 6`. -/
theorem isCompact_fourierBall_subcritical {q : ℝ} (hq : 2 < q) (h6 : q < 6)
    (C : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] : IsCompact (fourierBall (ENNReal.ofReal q) C) := by
  let s := (q + 6) / 2
  have hqs : q < s := by dsimp [s]; linarith
  have hs : s < 6 := by dsimp [s]; linarith
  apply isCompact_fourierBall_of_higher_moment (s := ENNReal.ofReal s)
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < s)).mpr hqs) ENNReal.ofReal_ne_top C
  exact subcritical_moment (hq.trans hqs) hs C

/-- For `r > 3/2` the products of two functions in a ball of `H¹` form a compact set in the space
dual to `L^r`. -/
theorem isCompact_formProducts_dual {r : ℝ} (hr : 3/2 < r) (C : ℝ)
    [ENNReal.HolderTriple (orbitalTestExponent r) (orbitalTestExponent r) (productTestExponent r)]
    [Fact (1 ≤ orbitalTestExponent r)] [Fact (1 ≤ productTestExponent r)] :
    IsCompact (formProducts (orbitalTestExponent r) (productTestExponent r) C) :=
  isCompact_formProducts_of_ball _ _ C
    (isCompact_fourierBall_subcritical (dual_factor_range hr).1 (dual_factor_range hr).2 C)

end ThermalCrystals.SpectralLimit
