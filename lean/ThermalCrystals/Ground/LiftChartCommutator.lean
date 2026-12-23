module

public import ThermalCrystals.Ground.LiftChartEnergy

/-! # The exact source created by a chart cutoff in the lifted weak equation -/

@[expose] public noncomputable section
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

omit [CompleteSpace F] in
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

omit [CompleteSpace F] in
/-- Commuting the scalar cutoff through the mixed energy pairing leaves a single Cartesian
derivative term. -/
theorem chart_energy_commutator (I : F →L[ℝ] H) (χ : Cutoff n) (w θ : energyGraph n I) :
    inner ℝ (cutEnergy I χ w) θ =
      inner ℝ w (cutEnergy I χ θ) - inner ℝ (chartError I χ w) (energyValue I θ) := by
  rw [energy_inner I (cutEnergy I χ w) θ,energy_inner I w (cutEnergy I χ θ),
    cutEnergy_transverse I χ w,cutEnergy_transverse I χ θ,
    cutColumn_symmetric χ (energyTransverse I w) (energyTransverse I θ)]
  simp only [chartError,sum_inner]
  simp only [partial_commutator I χ w θ,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end ThermalCrystals.Ground.LiftRegularity
