module

public import ThermalCrystals.Ground.TwoHoleTailWeightSymbols
public import ThermalCrystals.Ground.AngularTransverseMask

/-!
# Nested cutoffs for two tagged electrons

A smooth mask is one on the support of a mask with a larger hole scale
(`twoHoleSmoothRep_mul_of_scale`), and a cutoff that is one on the support of another cutoff
dominates its partial derivatives (`cutoffPartial_le_of_nested`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open Interacting Transport SmoothMultiplier SpectatorSymbol ColumnRegularity ColumnRegularity.TransverseDomain

/-- A two-hole factor is one on the support of a factor whose hole width is at least twice as large.
-/
theorem twoHoleFactor_mul_of_scale (c R θ : Cell) {δa δb : ℝ} (ha : 0 < δa) (hb : 0 < δb)
    (h : 4 * δa ≤ 2 * δb) : twoHoleFactor c R δa θ * twoHoleFactor c R δb θ = twoHoleFactor c R δb θ := by
  by_cases z : twoHoleFactor c R δb θ = 0
  · rw [z, mul_zero]
  have far : 2 * δb ≤ dist c θ ∧ 2 * δb ≤ dist R θ := by
    by_contra k
    simp only [not_and_or, not_le] at k
    exact z (twoHoleFactor_eq_zero_of_near hb k)
  rw [twoHoleFactor, holeFactor_eq_one ha (h.trans far.1), holeFactor_eq_one ha (h.trans far.2),
    one_mul, one_mul]

/-- The form-scale mask is one on the support of every mask at least twice as coarse. -/
theorem twoHoleSmoothRep_mul_of_scale (n : ℕ) (c R : Cell) {δa δb : ℝ} (ha : 0 < δa) (hb : 0 < δb)
    (h : 4 * δa ≤ 2 * δb) (q : SectorConfig n) :
    twoHoleSmoothRep n c R δa q * twoHoleSmoothRep n c R δb q = twoHoleSmoothRep n c R δb q := by
  change (∏ i, twoHoleFactor c R δa (q i).1) * (∏ i, twoHoleFactor c R δb (q i).1) =
    ∏ i, twoHoleFactor c R δb (q i).1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => twoHoleFactor_mul_of_scale c R (q i).1 ha hb h

/-- A continuous cutoff equal to one on the support of `f` is one on its closed support. -/
theorem eq_one_on_tsupport {f f' : Phys → ℝ} (hf' : Continuous f') (nest : ∀ y, f' y * f y = f y)
    {y : Phys} (hy : y ∈ tsupport f) : f' y = 1 := by
  have closed : IsClosed {y | f' y = 1} := isClosed_eq hf' continuous_const
  refine closure_minimal (fun z hz => ?_) closed hy
  change f z ≠ 0 at hz
  exact mul_right_cancel₀ hz ((nest z).trans (one_mul _).symm)

/-- The partial derivatives of a compactly supported smooth cutoff are dominated by any
continuous cutoff that is one on its support. -/
theorem cutoffPartial_le_of_nested {f f' : Phys → ℝ} (sm : ContDiff ℝ ∞ f) (cp : HasCompactSupport f)
    (hf' : Continuous f') (nest : ∀ y, f' y * f y = f y) :
    ∃ B ≥ (0:ℝ), ∀ j y, |Spectator.cutoffPartial f j y| ≤ B * |f' y| := by
  have cfd : Continuous (fderiv ℝ f) := sm.continuous_fderiv (by simp)
  have cpd : HasCompactSupport (fderiv ℝ f) := cp.fderiv (𝕜 := ℝ)
  obtain ⟨B, hB⟩ := cpd.exists_bound_of_continuous cfd
  refine ⟨max B 0, le_max_right _ _, fun j y => ?_⟩
  by_cases hy : y ∈ tsupport f
  · rw [eq_one_on_tsupport hf' nest hy, abs_one, mul_one]
    have le := (fderiv ℝ f y).le_opNorm (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at le
    exact (Real.norm_eq_abs _ ▸ le).trans ((hB y).trans (le_max_left _ _))
  · have z : fderiv ℝ f y = 0 := by
      by_contra k
      exact hy (support_fderiv_subset ℝ k)
    simp only [Spectator.cutoffPartial, z, zero_apply, abs_zero]
    positivity

end ThermalCrystals.Ground
