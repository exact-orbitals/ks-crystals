import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Kinetic

/-! # Move the complete y chart error onto the energy test -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def m1ChartTest (I : Q →L[ℝ] H) (η : Cutoff 3) : energyGraph 3 I →L[ℝ] Column 3 H :=
  ∑ i : Fin 3, ((tagCutMap (cutDeriv i η)).comp (energyGradient I i) +
    (1/2 : ℝ) • (tagCutMap (cutDeriv i (cutDeriv i η))).comp (energyValue I))

def m1ChartCost (η : Cutoff 3) : ℝ :=
  ∑ i : Fin 3, (‖(cutDeriv i η : Phys →ᵇ ℝ)‖ * Real.sqrt 2 +
    (1/2 : ℝ) * ‖(cutDeriv i (cutDeriv i η) : Phys →ᵇ ℝ)‖)

private theorem chart_apply (I : Q →L[ℝ] H) (η : Cutoff 3) (v : energyGraph 3 I) :
    m1ChartTest I η v = chartError I η v := by
  simp only [m1ChartTest, chartError, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, comp_apply]
  <;> rfl

private theorem chart_norm (I : Q →L[ℝ] H) (hI : ‖I‖ ≤ 1) (η : Cutoff 3) :
    ‖m1ChartTest I η‖ ≤ m1ChartCost η := by
  apply opNorm_le_bound _ (by unfold m1ChartCost; positivity)
  intro v
  rw [chart_apply]
  have val : ‖energyValue I v‖ ≤ ‖v‖ :=
    (I.norm_compLp_le (energyTransverse I v)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hI).trans (WithLp.norm_fst_le _ v.val))
  refine (chartError_norm I η v).trans ?_
  rw [m1ChartCost, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_mul, mul_assoc, mul_assoc (1/2 : ℝ)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((energyGradient I i).le_of_opNorm_le (energyGradient_norm_le I i) v)
      (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left val (norm_nonneg _)) (by norm_num))

/-- Apply the adjoint before differentiating in X. The entire y chart
error costs a single [j,k] kinetic row. -/
theorem m1_chart_rows (I : Q →L[ℝ] H) (hI : ‖I‖ ≤ 1) (R : E →L[ℝ] energyGraph 3 I)
    {D : ℝ} (hR : ‖R‖ ≤ Real.sqrt D) (χ : Cutoff n) (η : Cutoff 3) (j k : Fin 3)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 U) {C : ℝ} (cap : mixedJetNormSq U p 2 ≤ C^2) :
    TopZeroHasRows p (((m1ChartTest I η).comp R).adjoint.compLpL 2 volume
      (cutColumn χ (topZeroSlices (U [] [j,k]))))
      (fun b => (m1ChartCost η * Real.sqrt D) * (topZeroCutCost χ b * |C|)) := by
  have bound : ‖((m1ChartTest I η).comp R).adjoint‖ ≤ m1ChartCost η * Real.sqrt D := by
    rw [LinearIsometryEquiv.norm_map]
    have h := chart_norm I hI η
    exact ((m1ChartTest I η).opNorm_comp_le R).trans
      (mul_le_mul h hR (norm_nonneg R) ((norm_nonneg (m1ChartTest I η)).trans h))
  exact topZero_rows_fiber _ bound (x_cut_rows χ jet [j,k] (by simp) cap)

end ThermalCrystals.Ground.LiftRegularity
