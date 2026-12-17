import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.SobolevTraceBase

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

/-- The observed graph state already has a first X jet. The principal
operator and the ordered pair can use it before any higher row estimates. -/
theorem observedEnergyJet {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X : E →L[ℝ] H) (P : H →L[ℝ] H) (w : energyGraph n X) :
    ∃ T : List (Fin n) → Space n → H, IsHilbertSobolevJet 1 T ∧
      P.compLpL 2 volume (energyValue X w) = jetColumn (T []) := by
  have jet := (physicalEnergyJet_sobolev (n := n) X 0 (fun _ => w) (by simp)).map_clm P
  refine ⟨_, jet, ?_⟩
  exact Lp.ext ((P.coeFn_compLpL (energyValue X w)).trans
    (jetColumn_ae (jet.memLp [] (by simp))).symm)

end ThermalCrystals.Ground.ColdGain
