module

public import ThermalCrystals.Ground.LiftDriftSource

/-! # Spectator-form and second-tag rows of the transverse graph -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n m : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace F] in
/-- Injectivity of the spectator evaluation already implies injectivity of the
second-tag form evaluation, without a lower norm estimate. -/
theorem energyValue_injective (I : F →L[ℝ] H) (hinj : Function.Injective I) :
    Function.Injective (energyValue (n := m) I) := by
  intro u v h
  have tr : energyTransverse I u=energyTransverse I v := by
    apply Lp.ext
    change I.compLpL 2 volume (energyTransverse I u)=I.compLpL 2 volume (energyTransverse I v) at h
    filter_upwards [I.coeFn_compLpL (energyTransverse I u),I.coeFn_compLpL (energyTransverse I v)] with x e1 e2
    exact hinj ((e1.symm.trans (congrArg (fun t : Column m H => t x) h)).trans e2)
  have gr (j : Fin m) : energyGradient I j u=energyGradient I j v := by
    have a := difference_tendsto _ _ (energyValue_gradient I u) j
    have b := difference_tendsto _ _ (energyValue_gradient I v) j
    rw [h] at a
    exact tendsto_nhds_unique a b
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext tr
  apply WithLp.ofLp_injective 2
  funext j
  exact smul_right_injective _ (by positivity : Real.sqrt 2 ≠ 0) (gr j)

end ThermalCrystals.Ground.LiftRegularity
