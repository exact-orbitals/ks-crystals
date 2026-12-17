import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.LiftFormTerms
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Chart

/-! # The ordinary X term and the paired Y flux before X localization -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Here d is the sum over t of Dₖ(cₜ Dₜ U). The column h is the
kinetic [j,k] value before localization in y. The lower form inputs
u, uj, uk already contain η and a single spectator weight. -/
def m1ModeFlux (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (η : Cutoff 3) (j : Fin 3) (d h : Column n (Column 3 H))
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u uj uk : Column n (Column 3 Q)) : Column n E :=
  ((energyGradient I j).comp R.toContinuousLinearMap).adjoint.compLpL 2 volume
      ((tagCutMap η).compLpL 2 volume d) +
    ((m1ChartTest I η).comp R.toContinuousLinearMap).adjoint.compLpL 2 volume h +
    m1FormTerms ((energyTransverse I).comp R.toContinuousLinearMap) B₂ Bk Bj u uj uk

/-- The X drift and scalar shift in the once-weighted ordinary column. -/
def m1ModeOrdinary (J : E →L[ℝ] H) (P : H →L[ℝ] H) (w : energyGraph n J) (κ c : ℝ) :
    Column n H :=
  P.compLpL 2 volume (originalDriftForcing J κ (fun _ => 0) w) +
    c • P.compLpL 2 volume (energyValue J w)

/-- The X part of the tested ordinary source after moving the X
kinetic term to the right. The shift here is C + ζ²/2. -/
def m1ModeKinetic (κ c : ℝ) (T : List (Fin n) → Space n → H) (φ : Space n → ℝ) : H :=
  (∫ x, φ x • physicalDriftSource κ (fun _ _ => 0) T [] x) +
    c • (∫ x, φ x • T [] x) -
    (1/2:ℝ) • ∑ i, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • T [i] x

end ThermalCrystals.Ground.LiftRegularity
