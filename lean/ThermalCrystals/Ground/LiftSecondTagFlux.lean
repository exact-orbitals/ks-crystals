import ThermalCrystals.Ground.LiftSecondTagDrift

/-! # Uniform masked flux control for the second-tag commutators -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H F V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Multiplication in the spectator variables commutes with the signed bounded
part of every differentiated radial coefficient. -/
theorem secondTagDriftMap_comm (K : H →L[ℝ] H) (ζ : ℝ) (j : Fin 3) (a : List (Fin 3)) :
    (secondTagDriftMap ζ j a).comp (K.compLpL 2 volume) =
    (K.compLpL 2 volume).comp (secondTagDriftMap ζ j a) := by
  ext1 v
  apply Lp.ext
  filter_upwards [secondTagDriftMap_ae ζ j a (K.compLpL 2 volume v),K.coeFn_compLpL v,
    K.coeFn_compLpL (secondTagDriftMap ζ j a v),secondTagDriftMap_ae ζ j a v] with y h1 h2 h3 h4
  change secondTagDriftMap ζ j a (K.compLpL 2 volume v) y=K.compLpL 2 volume (secondTagDriftMap ζ j a v) y
  rw [h1,h2,h3,h4,map_smul]

local instance graphRealProduct (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

end ThermalCrystals.Ground.LiftRegularity
