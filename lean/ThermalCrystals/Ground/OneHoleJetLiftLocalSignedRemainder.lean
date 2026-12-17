import ThermalCrystals.Ground.OneHoleJetLiftLocalFormThreeGain
import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveCut

/-! # Separate the regular source from the drift and cutoff pairing

Take one backward difference on the graph for the part already
controlled in Hˢ. The remainder keeps its sign, all angular modes
selected by the original test, and the same ordered differences.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private step_add signed_back real_column_add from
  ThermalCrystals.Ground.OneHoleJetLiftLocalFormThreeGain
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- The remaining one-sided budget on the exact energy test. -/
def OneHoleSignedHalf (I : F →L[ℝ] H) (T : ℝ) :
    ℕ → energyGraph 3 I → Column 3 H → Prop
  | 0, v, f => inner ℝ f (energyValue I v) ≤ (1/2 : ℝ)*‖v‖^2 + T
  | s+1, v, f => ∀ (j : Fin 3) (t : ℝ),
      let e := EuclideanSpace.single j (1:ℝ)
      OneHoleSignedHalf I T s (energyDifference I e t v) (difference e t f)

/-- The regular source needs one fewer derivative than the test.
No unprojected bound on the remainder is used. -/
theorem oneHole_signed_top_add_order (I : F →L[ℝ] H) (s : ℕ) (v : energyGraph 3 I)
    (f g : Column 3 H) {T R : ℝ} (rest : OneHoleSignedHalf I T (s+1) v f)
    (paid : OneHoleModeOrder s g R) :
    OneHoleSignedTop I (T + 4*R^2) (s+1) v (f+g) := by
  induction s generalizing v f g with
  | zero =>
    intro i h e
    let z := energyDifference I e h v
    have first : inner ℝ (difference e h f) (energyValue I z) ≤ (1/2:ℝ)*‖z‖^2 + T :=
      rest i h
    have second := signed_back I z g i h (R := R) (oneHole_order_mass paid)
    change inner ℝ (difference e h g) (energyValue I z) ≤ (1/4:ℝ)*‖z‖^2 + 4*R^2 at second
    change inner ℝ (difference e h (f+g)) (energyValue I z) ≤ (3/4:ℝ)*‖z‖^2 + (T + 4*R^2)
    rw [step_add,real_column_add]
    linarith only [first,second]
  | succ s ih =>
    intro i h e
    rw [step_add]
    exact ih _ _ _ (rest i h) (oneHole_order_step paid i h)

/-- Both minus signs belong to the original gauged weak equation.
This is a single column even where the derivative of φ is nonzero. -/
def oneHoleDriftCut (Z : ℝ) (φ : Cutoff 3) (V : Column 3 H) (g : Fin 3 → Column 3 H) :
    Column 3 H :=
  -(∑ j, oneHoleAxisDir Z j (cutColumn φ (g j))) -
    ∑ j, (cutColumn (cutDeriv j φ) (g j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) V)

end ThermalCrystals.Ground.LiftRegularity
