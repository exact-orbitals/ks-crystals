import ThermalCrystals.Ground.AxisBootstrapChartMass
import ThermalCrystals.Ground.MixedPointValueHolderStatement

/-! Uniform size and joint variation of a doubly gauged lifted mode. -/
noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground
open AxisBootstrap

/-- The joint modulus uses the first-coordinate order d+2. Dropping the
last derivative preserves the energy bound and the point representative. -/
theorem moving_lift_bound (holder : mixed_pointValue_holder_statement.{0})
    (d : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2*d+3)) → List (Fin 3) →
        EuclideanSpace ℝ (Fin (2*d+3)) × EuclideanSpace ℝ (Fin 3) → K),
      IsMixedSobolevJet (d+3) 2 J → mixedJetNormSq J (d+3) 2 ≤ B →
      (∀ z : Chart d, ‖mixedPointValue J z.1 z.2‖ ≤ C) ∧
      (∀ z z' : Chart d, ‖mixedPointValue J z.1 z.2 - mixedPointValue J z'.1 z'.2‖ ≤
        C * Real.sqrt ‖z-z'‖) := by
  obtain ⟨A,hA,point⟩ := mixed_pointValue.{0} (2*d+3) 3 (d+3) 2 (by omega) (by norm_num)
  obtain ⟨H,hH,osc⟩ := holder (2*d+3) 3 (d+2) 2 (by omega) (by norm_num)
  refine ⟨max (Real.sqrt (A*B)) (Real.sqrt (2*H*B)),
    (Real.sqrt_nonneg _).trans (le_max_left _ _),?_⟩
  intro K _ _ _ _ _ J hJ energy
  constructor
  · intro z
    exact (Real.le_sqrt_of_sq_le (((point K J hJ).2.2 z.1 z.2).trans
      (mul_le_mul_of_nonneg_left energy hA))).trans (le_max_left _ _)
  intro z z'
  have lower : IsMixedSobolevJet (d+2) 2 J := by
    simpa only [List.append_nil] using hJ.shiftX [] (d+2) (by simp only [List.length_nil]; omega)
  have cap : mixedJetNormSq J (d+2) 2 ≤ B := by
    refine le_trans ?_ energy
    unfold mixedJetNormSq
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun i _ _ => Finset.sum_nonneg fun l _ => mixedJetIntegral_nonneg J i l [] []
  have step : ‖z.1-z'.1‖ + ‖z.2-z'.2‖ ≤ 2 * ‖z-z'‖ := by
    rw [two_mul ‖z-z'‖]
    exact add_le_add (norm_fst_le (z-z')) (norm_snd_le (z-z'))
  have sq : ‖mixedPointValue J z.1 z.2 - mixedPointValue J z'.1 z'.2‖ ^ 2 ≤
      2*H*B * ‖z-z'‖ := by
    refine ((osc K J lower z.1 z'.1 z.2 z'.2).trans
      (mul_le_mul_of_nonneg_left cap (by positivity))).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step hH) hB).trans_eq (by ring)
  refine (Real.le_sqrt_of_sq_le sq).trans ?_
  rw [Real.sqrt_mul (show 0 ≤ 2*H*B by positivity)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end ThermalCrystals.Ground
