module

public import ThermalCrystals.Ground.TwoTagSymbolBounds

/-!
# Mixed jets of smaller orders

A mixed jet of orders `(a, b)` is a mixed jet of all smaller orders, with a smaller mixed norm.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap Interacting Transport

section Orders
variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A mixed jet of orders `(a, b)` is a mixed jet of all smaller orders. -/
theorem IsMixedSobolevJet.of_le {a b a' b' : ℕ}
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}
    (hJ : IsMixedSobolevJet a b J) (ha : a' ≤ a) (hb : b' ≤ b) : IsMixedSobolevJet a' b' J where
  memLp w v hw hv := hJ.memLp w v (hw.trans ha) (hv.trans hb)
  weakX w v hw hv := hJ.weakX w v (lt_of_lt_of_le hw ha) (hv.trans hb)
  weakY w v hw hv := hJ.weakY w v (hw.trans ha) (lt_of_lt_of_le hv hb)

omit [NormedSpace ℝ K] in
/-- The mixed norm increases with the orders. -/
theorem mixedJetNormSq_mono {a b a' b' : ℕ}
    (J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K)
    (ha : a' ≤ a) (hb : b' ≤ b) : mixedJetNormSq J a' b' ≤ mixedJetNormSq J a b := by
  unfold mixedJetNormSq
  calc ∑ i ∈ Finset.range (a' + 1), ∑ l ∈ Finset.range (b' + 1), mixedJetIntegral J i l [] []
      ≤ ∑ i ∈ Finset.range (a' + 1), ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J i l [] [] :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (by omega)) fun l _ _ => mixedJetIntegral_nonneg J i l [] []
    _ ≤ ∑ i ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J i l [] [] :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun i _ _ =>
          Finset.sum_nonneg fun l _ => mixedJetIntegral_nonneg J i l [] []

end Orders

end ThermalCrystals.Ground
