import ThermalCrystals.Defs

/-!
# The canonical low-energy-transfer bound

A pair is ordered as (initial state, final state), and the first matrix entry is controlled
in the norm weighted by the final state.
-/

open scoped BigOperators

noncomputable section

namespace ThermalCrystals

variable {ι : Type*}

/-- Canonical Gibbs weight with the common partition function `Z`. -/
def transferGibbsWeight (β Z : ℝ) (E : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (-β * E i) / Z

/-- The matrix readout on transfers of energy at most `R`, including the boundary. -/
def lowTransferTerm (β Z R : ℝ) (E : ι → ℝ) (U W : ι → ι → ℂ) (p : ι × ι) : ℂ :=
  if E p.2 - E p.1 ≤ R then
    (transferGibbsWeight β Z E p.1 : ℂ) * star (U p.2 p.1) * W p.2 p.1
  else 0

/-- The initial-state weight on the cut is at most `exp (β * R)` times the final-state weight. -/
theorem transfer_gibbs_le (β Z R : ℝ) (E : ι → ℝ) (hβ : 0 < β) (hZ : 0 < Z)
    (i j : ι) (hcut : E j - E i ≤ R) :
    transferGibbsWeight β Z E i ≤ Real.exp (β * R) * transferGibbsWeight β Z E j := by
  unfold transferGibbsWeight
  rw [← mul_div_assoc, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ hZ.le
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hcut hβ.le
  linarith

private theorem norm_lowTransferTerm_le (β Z R : ℝ) (E : ι → ℝ) (U W : ι → ι → ℂ)
    (hβ : 0 < β) (hZ : 0 < Z) (p : ι × ι) :
    ‖lowTransferTerm β Z R E U W p‖ ≤
      Real.exp (β * R / 2) *
        (√(transferGibbsWeight β Z E p.2 * ‖U p.2 p.1‖ ^ 2) *
          √(transferGibbsWeight β Z E p.1 * ‖W p.2 p.1‖ ^ 2)) := by
  have hi : 0 ≤ transferGibbsWeight β Z E p.1 := by
    unfold transferGibbsWeight
    positivity
  have hj : 0 ≤ transferGibbsWeight β Z E p.2 := by
    unfold transferGibbsWeight
    positivity
  by_cases hcut : E p.2 - E p.1 ≤ R
  · rw [lowTransferTerm, ite_eq_left hcut, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hi, Real.sqrt_mul hj, Real.sqrt_mul hi,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hroot := Real.sqrt_le_sqrt (transfer_gibbs_le β Z R E hβ hZ p.1 p.2 hcut)
    have hexp : Real.exp (β * R) = Real.exp (β * R / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [Real.sqrt_mul (Real.exp_nonneg _), hexp, Real.sqrt_sq (Real.exp_nonneg _)] at hroot
    calc
      _ = √(transferGibbsWeight β Z E p.1) *
          (√(transferGibbsWeight β Z E p.1) * ‖U p.2 p.1‖ * ‖W p.2 p.1‖) := by
            nth_rw 1 [← Real.sq_sqrt hi]
            ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hroot (by positivity :
          0 ≤ √(transferGibbsWeight β Z E p.1) * ‖U p.2 p.1‖ * ‖W p.2 p.1‖) using 1
        ring
  · rw [lowTransferTerm, ite_eq_right hcut, norm_zero]
    positivity

/-- Weighted Cauchy–Schwarz on the low-transfer cut. The absolute sum converges and bounds
the norm of the complex readout. The estimate holds for every real cutoff. -/
theorem transfer_below_cutoff (β Z R : ℝ) (E : ι → ℝ) (U W : ι → ι → ℂ)
    (hβ : 0 < β) (hZ : 0 < Z)
    (hU : Summable fun p : ι × ι => transferGibbsWeight β Z E p.2 * ‖U p.2 p.1‖ ^ 2)
    (hW : Summable fun p : ι × ι => transferGibbsWeight β Z E p.1 * ‖W p.2 p.1‖ ^ 2) :
    Summable (fun p : ι × ι => ‖lowTransferTerm β Z R E U W p‖) ∧
      ‖∑' p : ι × ι, lowTransferTerm β Z R E U W p‖ ≤
        (∑' p : ι × ι, ‖lowTransferTerm β Z R E U W p‖) ∧
      (∑' p : ι × ι, ‖lowTransferTerm β Z R E U W p‖) ≤
        Real.exp (β * R / 2) *
          √(∑' p : ι × ι, transferGibbsWeight β Z E p.2 * ‖U p.2 p.1‖ ^ 2) *
          √(∑' p : ι × ι, transferGibbsWeight β Z E p.1 * ‖W p.2 p.1‖ ^ 2) := by
  let A (p : ι × ι) := transferGibbsWeight β Z E p.2 * ‖U p.2 p.1‖ ^ 2
  let B (p : ι × ι) := transferGibbsWeight β Z E p.1 * ‖W p.2 p.1‖ ^ 2
  have hA (p : ι × ι) : 0 ≤ A p := by
    unfold A transferGibbsWeight
    positivity
  have hB (p : ι × ι) : 0 ≤ B p := by
    unfold B transferGibbsWeight
    positivity
  have hsum (s : Finset (ι × ι)) :
      (∑ p ∈ s, ‖lowTransferTerm β Z R E U W p‖) ≤
        Real.exp (β * R / 2) * √(∑' p, A p) * √(∑' p, B p) := calc
    _ ≤ (∑ p ∈ s, Real.exp (β * R / 2) * (√(A p) * √(B p))) :=
      Finset.sum_le_sum fun p _ => norm_lowTransferTerm_le β Z R E U W hβ hZ p
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply (Real.sum_sqrt_mul_sqrt_le s hA hB).trans
      exact mul_le_mul (Real.sqrt_le_sqrt (hU.sum_le_tsum s fun p _ => hA p))
        (Real.sqrt_le_sqrt (hW.sum_le_tsum s fun p _ => hB p))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs := summable_of_sum_le (fun p => norm_nonneg (lowTransferTerm β Z R E U W p)) hsum
  exact ⟨hs, norm_tsum_le_tsum_norm hs, hs.tsum_le_of_sum_le hsum⟩

end ThermalCrystals
