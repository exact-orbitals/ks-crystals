import ThermalCrystals.Ground.TwoHoleTailAssemblyYBridge
import ThermalCrystals.Ground.GenericConormalFormRows

/-! The first transverse derivative of an x-word has a conormal
successor in the kinetic fibre, in the sense of compact tests. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ConormalGenerator} {U : Set Phys}

private theorem successor_pair (T : H →L[ℂ] H) (u : Lp H 2 μ)
    {φ : Phys → ℝ} (sm : Continuous φ) (cp : HasCompactSupport φ) :
    (∫ x, φ x • (T.compLp u) x) = T (∫ x, φ x • u x) := by
  have h := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport sm cp
  rw [← T.integral_comp_comm h]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLp u] with x hx
  rw [hx, T.map_smul_of_tower]

theorem physical_successor_comp {u v : Lp H 2 μ} (T : H →L[ℂ] H)
    (succ : V.WeakDerivativeOn U u v) :
    V.WeakDerivativeOn U (T.compLp u) (T.compLp v) := by
  intro φ sm cp inside
  have dc : HasCompactSupport (V.adjointTest φ) := cp.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support φ)
  change (∫ x, V.adjointTest φ x • (T.compLp u) x) = -∫ x, φ x • (T.compLp v) x
  have h : (∫ x, V.adjointTest φ x • u x) = -∫ x, φ x • v x := succ φ sm cp inside
  rw [successor_pair T u (V.adjointTest_smooth sm).continuous dc, h, map_neg,
    successor_pair T v sm.continuous cp]

theorem physical_successor_weak_limit {u v : Lp H 2 μ} {a b : ℕ → Lp H 2 μ}
    (ha : WeakTo a u) (hb : WeakTo b v) (succ : ∀ m, V.WeakDerivativeOn U (a m) (b m)) :
    V.WeakDerivativeOn U u v := by
  intro φ sm cp inside
  have ds := (V.adjointTest_smooth sm).continuous
  have dc : HasCompactSupport (V.adjointTest φ) :=
    cp.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support φ)
  change (∫ x, V.adjointTest φ x • u x) = -∫ x, φ x • v x
  refine ext_inner_left ℂ fun z => ?_
  rw [inner_integral_smul ds dc z, inner_neg_right, inner_integral_smul sm.continuous cp z]
  refine tendsto_nhds_unique (ha.inner_left (testVec ds dc z))
    ((hb.inner_left (testVec sm.continuous cp z)).neg.congr fun m => ?_)
  have h : (∫ x, V.adjointTest φ x • a m x) = -∫ x, φ x • b m x := succ m φ sm cp inside
  rw [← inner_integral_smul sm.continuous cp z, ← inner_integral_smul ds dc z, h, inner_neg_right]

namespace TransverseDomain

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine
