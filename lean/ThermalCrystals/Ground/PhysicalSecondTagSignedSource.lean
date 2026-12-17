import ThermalCrystals.Ground.PhysicalSecondTagSourceHardy

/-! # The signed second-tag source from the undifferentiated physical equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
variable {m : ℕ} {E X H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : X →L[ℝ] H) (T : X →L[ℝ] Column m E)

/-- At a fixed y the transverse row is the actual X column in the form space. -/
def jointFormRow (w : List (Fin 3) → energyGraph 3 V) (a : List (Fin 3)) : Column 3 (Column m E) :=
  T.compLpL 2 volume (energyTransverse V (w a))

def jointFormTest (B : Phys → E →L[ℝ] E) (u : Column 3 (Column m E)) (θ : Column m E) (φ : Phys → ℝ) : ℝ :=
  ∫ y, φ y * ∫ x, inner ℝ (B y (u y x)) (θ x)

end ThermalCrystals.Ground.LiftRegularity
