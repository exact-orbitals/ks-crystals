import ThermalCrystals.Ground.TheoremJIdentificationStatements
import ThermalCrystals.Ground.MixedPointValueHolderStatement
import ThermalCrystals.Ground.TheoremJTestsGlue

/-!
# Theorem J (B′-S): equicontinuous representatives of the tested scalars

* `IsMixedSobolevJet.of_le`, `mixedJetNormSq_mono`: a mixed jet of orders `(a, b)` is a jet of
  every smaller orders, with a smaller mixed norm.

On volumes past the `L₀`, the lifted-mode jet bound at degree `k` gives a mixed jet `J_K0` of `J₀ U_k^b` in
`H_X^{k+4} H_y²(K)` with norm at most `C` on the chart `ball 0 r_chart × ball 0 s_chart`. Testing
with `Ξ_n` (`⟨Ξ_n, J₀ v⟩ = ⟨Ξ_n, v⟩`, `‖Ξ_n‖ ≤ U`) gives a scalar mixed jet with norm at most `U C`
whose base is `e^{κ‖X‖ + ζ‖y‖} a_{k,Ξ_n}` almost everywhere on the chart. Its point value
(`mixed_pointValue`, D4) is a continuous version bounded by `√C_D U C`, and the leaf at the orders
`(k + 2, 2)` gives the common modulus `‖P(z) − P(z')‖ ≤ √(2 C_H U² C² ‖z − z'‖)`. The
representative is `ã_n(z) = e^{−κ‖X‖ − ζ‖y‖} P_n(z)`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

section Orders
variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- A mixed jet of orders `(a, b)` is a mixed jet of every smaller orders. -/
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
