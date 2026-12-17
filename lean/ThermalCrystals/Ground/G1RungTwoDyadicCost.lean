import ThermalCrystals.Ground.G1RungTwoDyadicCostStatements
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Sum the weighted receiver costs with the exact geometric constant -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground

theorem g1_rungTwo_dyadic_cost_holds : g1_rungTwo_dyadic_cost_statement := by
  intro L ε₀ ε A hε hA cost hcost
  let d := ε - ε₀
  let u := -2 * d * Real.log 2
  let r := Real.exp u
  let M := A * Real.exp (2 * d * L)
  have hd : 0 < d := sub_pos.mpr hε
  have hu : u < 0 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    change -2 * d * Real.log 2 < 0
    exact mul_neg_of_neg_of_pos (by linarith) hlog
  have hr₀ : 0 ≤ r := Real.exp_nonneg _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr hu
  have hM : 0 ≤ M := mul_nonneg hA (Real.exp_nonneg _)
  have hgeom : Summable (fun n : ℕ => M * r ^ n) :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left M
  have hb (n : ℕ) : A * Real.exp (2 * d * g1HalfWindowTop L n) = M * r ^ n := by
    dsimp only [M, r]
    rw [← Real.exp_nat_mul, mul_assoc A, ← Real.exp_add]
    apply congrArg (fun x : ℝ => A * Real.exp x)
    unfold g1HalfWindowTop u
    ring
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (M * r ^ n) := by
      refine tsum_le_tsum fun n => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have mono : ENNReal.ofReal (Real.exp (2 * ε * g1HalfWindowTop L n)) * (∫⁻ y, cost n y) ≤
          ENNReal.ofReal (Real.exp (2 * ε * g1HalfWindowTop L n)) *
            ENNReal.ofReal (A * Real.exp (-2 * ε₀ * g1HalfWindowTop L n)) := by
        gcongr <;> exact hcost n
      refine mono.trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← hb]
      apply congrArg ENNReal.ofReal
      rw [mul_left_comm (Real.exp _) A, ← Real.exp_add]
      apply congrArg (fun x : ℝ => A * Real.exp x)
      dsimp only [d]
      ring
    _ = ENNReal.ofReal (M / (1-r)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hM (pow_nonneg hr₀ n)) hgeom,
        tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, div_eq_mul_inv]
    _ = _ := rfl

end ThermalCrystals.Ground
