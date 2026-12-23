module

public import ThermalCrystals.Ground.SecondTagDrift
public import ThermalCrystals.Ground.HomogeneousFamily

/-! # The derivatives of the direction of the second tag -/

@[expose] public noncomputable section
open Set
namespace ThermalCrystals.Ground.LiftRegularity

/-- The components of `y / ‖y‖` and their derivatives. -/
theorem exists_unitField : ∃ (C : ℝ) (e : Fin 3 → Multiset (Fin 6) → Euclid 6 → ℝ),
    IsUnitField C e := by
  have each (k : Fin 3) := exists_homogeneous_family tagY (g := fun y : Phys => y k / ‖y‖) (a := 0)
    (((EuclideanSpace.proj k : Phys →L[ℝ] ℝ).contDiff.contDiffOn).div
      (contDiff_id.contDiffOn.norm ℝ fun _ hy => hy) fun _ hy => norm_ne_zero_iff.mpr hy)
    fun t ht y _ => by
      rw [zpow_zero, one_mul, norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul,
        mul_div_mul_left _ _ ht.ne']
  choose e value cont deriv zero size using each
  choose D hD₀ hD using size
  have zero' (k c) (hc : orderX c ≠ 0) (z) (hz : tagY z ≠ 0) : e k c z = 0 := by
    obtain ⟨i, b, rfl⟩ := exists_letterX hc
    exact zero k _ (letterX i) (Multiset.mem_cons_self _ _) (tagY_single_letterX i) z hz
  refine ⟨∑ k, (D k 0 + D k 1), e, Finset.sum_nonneg fun k _ => add_nonneg (hD₀ k 0) (hD₀ k 1),
    value, cont, deriv, zero', fun k c hc z hz => ?_⟩
  have le : D k 0 + D k 1 ≤ ∑ k, (D k 0 + D k 1) :=
    Finset.single_le_sum (f := fun k => D k 0 + D k 1)
      (fun k _ => add_nonneg (hD₀ k 0) (hD₀ k 1)) (Finset.mem_univ k)
  have pos : 0 ≤ ‖tagY z‖⁻¹ ^ orderY c := pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _
  by_cases hx : orderX c = 0
  · have card : c.card = orderY c := by rw [← orderX_add_orderY, hx, zero_add]
    refine (hD k (orderY c) c card z hz).trans ?_
    rw [zero_sub, zpow_neg, zpow_natCast, ← inv_pow]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ le) pos
    interval_cases orderY c
    · exact le_add_of_nonneg_right (hD₀ k 1)
    · exact le_add_of_nonneg_left (hD₀ k 0)
  · rw [zero' k c hx z hz, abs_zero]
    exact mul_nonneg ((add_nonneg (hD₀ k 0) (hD₀ k 1)).trans le) pos

end ThermalCrystals.Ground.LiftRegularity
