module

public import ThermalCrystals.Ground.ConormalSpectatorMultiplier
public import ThermalCrystals.Ground.SelectedPairJointJets
public import ThermalCrystals.Ground.TwoHoleTailStepCosts
public import ThermalCrystals.L2Norm

/-! Pointwise domination by a wider spectator multiplier controls the sum of squared multiplier
norms of a column. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier ColumnRegularity TransverseDomain


private theorem l2sq_integrable {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] (v : Lp K 2 μ) : Integrable (fun x => ‖v x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

/-- A summed family of spectator symbols dominated in square sum by one symbol multiplies
to a family of columns dominated in square sum, with no factor of the family size. -/
theorem twoHoleColumnMult_sum_sq_le {S : Lattice} {n : ℕ} {ι : Type*} [Fintype ι] (d : ι → Rep n)
    (h : Rep n) {c : ℝ} (dom : ∀ q, (∑ i, (d i q)^2) ≤ c^2 * (h q)^2) (w : ColumnSpace' S n) :
    (∑ i, ‖twoHoleColumnMult S (d i) w‖^2) ≤ c^2 * ‖twoHoleColumnMult S h w‖^2 := by
  simp_rw [← integral_norm_sq_Lp]
  rw [← integral_finsetSum _ (fun i _ => l2sq_integrable _), ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => l2sq_integrable _))
    ((l2sq_integrable _).const_mul _)
  filter_upwards [Filter.eventually_all.mpr fun i => twoHoleColumnMult_ae (S := S) (d i) w,
    twoHoleColumnMult_ae (S := S) h w] with p hd hh
  simp only [hd, hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
  calc (∑ i, (d i p.2.2.2)^2) * ‖w p‖^2 ≤ (c^2 * (h p.2.2.2)^2) * ‖w p‖^2 :=
        mul_le_mul_of_nonneg_right (dom _) (sq_nonneg _)
    _ = _ := by ring

end ThermalCrystals.Ground
