import ThermalCrystals.Ground.LiftClosedSpectatorTests

/-! # The squared spectator mask on arbitrary compact mixed-energy tests -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

section
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem transverseMask_interior (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) {U : Set (Space n)} {θ : energyGraph n I} (h : InteriorEnergyTest I U θ) :
    InteriorEnergyTest I U (transverseMask I A K compat θ) := by
  obtain ⟨C,c,sub,off⟩ := h
  refine ⟨C,c,sub,?_⟩
  rw [transverseMask_value]
  filter_upwards [K.coeFn_compLpL (energyValue I θ),off] with x read supp
  exact fun hx => read.trans (by rw [supp hx,map_zero])

private theorem twice_range (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A=K.comp I)
    (θ : energyGraph n I) : ∀ᵐ y ∂volume, energyTransverse I (transverseMask I A K compat
      (transverseMask I A K compat θ)) y ∈ Set.range (fun z => A (A z)) := by
  simp only [transverseMask_transverse]
  filter_upwards [A.coeFn_compLpL (A.compLpL 2 volume (energyTransverse I θ)),
    A.coeFn_compLpL (energyTransverse I θ)] with y e q
  exact ⟨energyTransverse I θ y,(e.trans (congrArg A q)).symm⟩
end

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local instance maskedModeRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

end ThermalCrystals.Ground.LiftRegularity
