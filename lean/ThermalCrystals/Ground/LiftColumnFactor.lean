import ThermalCrystals.Ground.LiftTransverseMask

/-! # Factor a column map through an intermediate observation

Prove the identity on a single fiber. Its extension to L² and the
norm comparison for a contractive second map are independent of the
particular graph, chart or mask.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.LiftRegularity.ColumnTransport

variable {n : ℕ} {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem factor (P : E →L[ℝ] F) (K : F →L[ℝ] H) (V : E →L[ℝ] H)
    (act : ∀ z, V z = K (P z)) (u : Column n E) :
    V.compLpL 2 volume u = K.compLpL 2 volume (P.compLpL 2 volume u) := by
  have eq : V = K.comp P := ContinuousLinearMap.ext act
  exact (congrArg (fun L : E →L[ℝ] H => L.compLpL 2 (volume : Measure (Space n)) u) eq).trans
    (fiber_comp P K u).symm

end ThermalCrystals.Ground.LiftRegularity.ColumnTransport
