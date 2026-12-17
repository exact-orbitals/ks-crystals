import ThermalCrystals.Ground.LiftChartEnergy

/-! # The exact source created by a chart cutoff in the lifted weak equation -/

noncomputable section
open MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The positive sign convention gives minus this column on the localized right-hand
side: ∇χ·∇w + (Δχ/2) w. -/
def chartError (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) : Column n H :=
  ∑ j, (cutColumn (cutDeriv j χ) (energyGradient I j w) +
    (1/2 : ℝ) • cutColumn (cutDeriv j (cutDeriv j χ)) (energyValue I w))

private theorem partial_commutator (I : F →L[ℝ] H) (χ : Cutoff n) (w θ : energyGraph n I)
    (j : Fin n) :
    inner ℝ (energyGradient I j (cutEnergy I χ w)) (energyGradient I j θ) =
      inner ℝ (energyGradient I j w) (energyGradient I j (cutEnergy I χ θ)) -
      2 * inner ℝ (cutColumn (cutDeriv j χ) (energyGradient I j w) +
        (1/2 : ℝ) • cutColumn (cutDeriv j (cutDeriv j χ)) (energyValue I w)) (energyValue I θ) := by
  let d := cutDeriv j χ
  have weak := cutColumn_gradient d (energyValue I w) (energyGradient I · w) (energyValue_gradient I w)
  have green := weakColumn_green _ (energyValue I θ) _ (energyGradient I · θ) weak (energyValue_gradient I θ) j
  simp only [inner_add_left] at green
  simp only [cutEnergy_gradient,inner_add_left,inner_add_right,real_inner_smul_left,
    cutColumn_symmetric χ (energyGradient I j w) (energyGradient I j θ)]
  rw [← cutColumn_symmetric (cutDeriv j χ) (energyGradient I j w) (energyValue I θ)]
  dsimp only [d] at green
  linarith only [green]

theorem chart_energy_commutator (I : F →L[ℝ] H) (χ : Cutoff n) (w θ : energyGraph n I) :
    inner ℝ (cutEnergy I χ w) θ =
      inner ℝ w (cutEnergy I χ θ) - inner ℝ (chartError I χ w) (energyValue I θ) := by
  rw [energy_inner I (cutEnergy I χ w) θ,energy_inner I w (cutEnergy I χ θ),
    cutEnergy_transverse I χ w,cutEnergy_transverse I χ θ,
    cutColumn_symmetric χ (energyTransverse I w) (energyTransverse I θ)]
  simp only [chartError,sum_inner]
  simp only [partial_commutator I χ w θ,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

/-- The cost uses the first derivatives of the padded column and the first two
derivatives of the fixed cutoff. -/
theorem chartError_norm (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) :
    ‖chartError I χ w‖ ≤ ∑ j, (‖(cutDeriv j χ : Space n →ᵇ ℝ)‖ * ‖energyGradient I j w‖ +
      (1/2:ℝ) * (‖(cutDeriv j (cutDeriv j χ) : Space n →ᵇ ℝ)‖ * ‖energyValue I w‖)) := by
  unfold chartError
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (norm_add_le _ _).trans
  apply add_le_add (cutColumn_norm _ _)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left (cutColumn_norm _ _) (by norm_num)

end ThermalCrystals.Ground.LiftRegularity
