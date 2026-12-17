import ThermalCrystals.Ground.G1EulerSymbolRowStatements
import Mathlib.Topology.ContinuousMap.Compact
import ThermalCrystals.Ground.G1PhysicalMatrixDerivative

/-! # Test the entire compact model with one scalar functional -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace ThermalCrystals.Ground

open private g1_spectator_matrix_eq_integral from ThermalCrystals.Ground.G1PhysicalMatrixDerivative

variable {S : Lattice} {n : ℕ} {D : Type*} [TopologicalSpace D] [CompactSpace D]
  [MeasurableSpace D] [BorelSpace D]

private theorem g1_compact_symbol_bdd
    {q : ColumnIndex' n → D} (hq : Measurable q) {a : ColumnIndex' n → ℝ}
    (ha : BddSymbol a) (F : C(D, ℝ)) : BddSymbol (fun p => a p * F (q p)) := by
  obtain ⟨B,hB⟩ := ha.bdd
  refine ⟨ha.meas.mul (F.continuous.measurable.comp hq), B * ‖F‖, fun p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB p) (by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (q p))
    (abs_nonneg _) ((abs_nonneg _).trans (hB p))

private theorem g1_compact_tested_functional
    {q : ColumnIndex' n → D} (hq : Measurable q)
    {a : ColumnIndex' n → ℝ} (ha : BddSymbol a) (u v : ColumnSpace' S n) :
    ∃ L : C(D, ℝ) →L[ℝ] ℝ, ∀ F : C(D, ℝ),
      L F = (⟪u, spectatorMul' S n (fun p => a p * F (q p)) v⟫_ℂ).re := by
  let μ := columnMeasure' S n
  let W (p : ColumnIndex' n) := (⟪u p, v p⟫_ℂ).re
  let w (p : ColumnIndex' n) := a p * W p
  have hW : Integrable W μ := Complex.reCLM.integrable_comp (L2.integrable_inner u v)
  have hw : Integrable w μ := by
    obtain ⟨B,hB⟩ := ha.bdd
    refine (hW.norm.const_mul B).mono'
      (ha.meas.aestronglyMeasurable.mul hW.aestronglyMeasurable) (.of_forall fun p => ?_)
    change ‖a p * W p‖ ≤ B * ‖W p‖
    rw [norm_mul, Real.norm_eq_abs (a p)]
    exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _)
  let test (F : C(D, ℝ)) (p : ColumnIndex' n) := F (q p) * w p
  have hbound (F : C(D, ℝ)) (p : ColumnIndex' n) : ‖test F p‖ ≤ ‖F‖ * ‖w p‖ := by
    change ‖F (q p) * w p‖ ≤ ‖F‖ * ‖w p‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm (q p)) (norm_nonneg _)
  have ht (F : C(D, ℝ)) : Integrable (test F) μ :=
    (hw.norm.const_mul ‖F‖).mono'
      ((F.continuous.measurable.comp hq).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (.of_forall (hbound F))
  let L₀ : C(D, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∫ p, test F p ∂μ
      map_add' := fun F G => by
        change (∫ p, (F (q p) + G (q p)) * w p ∂μ) = _
        simp only [add_mul]
        exact integral_add (ht F) (ht G)
      map_smul' := fun c F => by
        change (∫ p, (c * F (q p)) * w p ∂μ) = c * (∫ p, test F p ∂μ)
        simp only [mul_assoc]
        exact integral_const_mul c (test F) }
  let L := L₀.mkContinuous (∫ p, ‖w p‖ ∂μ) (fun F => by
    change ‖∫ p, test F p ∂μ‖ ≤ (∫ p, ‖w p‖ ∂μ) * ‖F‖
    calc
      _ ≤ ∫ p, ‖test F p‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ p, ‖F‖ * ‖w p‖ ∂μ := integral_mono (ht F).norm (hw.norm.const_mul _) (hbound F)
      _ = _ := by rw [integral_const_mul, mul_comm])
  refine ⟨L, fun F => ?_⟩
  rw [g1_spectator_matrix_eq_integral (g1_compact_symbol_bdd hq ha F) u v]
  change (∫ p, test F p ∂μ) = ∫ p, (a p * F (q p)) * W p ∂μ
  refine integral_congr_ae (.of_forall fun p => ?_)
  change F (q p) * (a p * W p) = (a p * F (q p)) * W p
  ring

end ThermalCrystals.Ground
