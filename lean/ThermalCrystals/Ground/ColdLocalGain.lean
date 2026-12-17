import ThermalCrystals.Ground.LiftSupported
import ThermalCrystals.Ground.ColdSignedGain
import ThermalCrystals.Ground.LiftJointColumns
import ThermalCrystals.Ground.LiftMixedWindow

/-! # Transport a signed gain to the given first derivative

Only the values have to agree on the ball. Test twice there, once
against each of the two representations of the first derivative.
This avoids choosing a common pointwise representative of either.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Set
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity M1Tight

variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "Z" => Space n × Phys

theorem xEdge {O : Set Z} {f : Z → K} {g : Fin n → Z → K}
    (h : HasMixedWeakGradientX f g) (i : Fin n) : edge O f (g i) (ex i) := by
  intro φ hs hc _
  simpa [ex, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq'] using
    h φ hs hc (EuclideanSpace.single i 1)

/-- A scalar multiplier supported in O turns local agreement into
global agreement. This applies to cutoffs and to derivatives of tests. -/
theorem supported_smul {O : Set Z} {t : Z → ℝ} {f g : Z → K}
    (ho : MeasurableSet O) (sub : tsupport t ⊆ O) (same : f =ᵐ[volume.restrict O] g) :
    (fun z => t z • f z) =ᵐ[volume] fun z => t z • g z :=
  smul_of_local ho sub same

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {I : F →L[ℝ] Column 3 K} {P : Gate I}

end ThermalCrystals.Ground.ColdGain
