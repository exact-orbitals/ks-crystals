import ThermalCrystals.Ground.LiftTransverseMask
import ThermalCrystals.Ground.LiftDifferenceSobolev

/-! # Linear maps and scalar tests on a Hilbert column

The observation is an equality of vectors or of continuous linear maps.
Clients never have to choose pointwise representatives of the columns.
-/

noncomputable section
open MeasureTheory

namespace ThermalCrystals.Ground.LiftRegularity

-- Keep the dependency on the integral implementation at this boundary.
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

namespace ColumnTransport

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Moving a bounded real linear map through a single scalar observation. -/
theorem probe_map (K : F →L[ℝ] H) {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    (u : Column n F) : probe b (K.compLpL 2 volume u) = K (probe b u) :=
  probe_fiber K b u

/-- The same identity as an equality of maps, usable under an outer column. -/
theorem probe_comp (K : F →L[ℝ] H) {φ : Space n → ℝ} (b : MemLp φ 2 volume) :
    (probe (H := H) b).comp (K.compLpL 2 volume) = K.comp (probe (H := F) b) :=
  ContinuousLinearMap.ext fun u => probe_map K b u

/-- An intertwining relation on the fibre lifts to the entire column. -/
theorem intertwine (P : F →L[ℝ] H) (M : F →L[ℝ] F) (A : H →L[ℝ] H)
    (comm : P.comp M = A.comp P) (u : Column n F) :
    A.compLpL 2 volume (P.compLpL 2 volume u) =
      P.compLpL 2 volume (M.compLpL 2 volume u) := by
  have transport := congrArg (fun B : F →L[ℝ] H =>
    B.compLpL 2 (volume : Measure (Space n)) u) comm
  exact (fiber_comp P A u).trans (transport.symm.trans (fiber_comp M P u).symm)

end ColumnTransport
end ThermalCrystals.Ground.LiftRegularity
