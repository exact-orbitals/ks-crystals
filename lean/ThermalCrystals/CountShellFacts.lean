module

public import ThermalCrystals.TaggedHessianShellKinematics

/-! # Two facts for the sum over the shells of the count -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier


/-- The localized plane wave has the spin of the plane wave. -/
theorem cutoffPlaneWave_spin (S : Lattice) (θ : C(Cell,ℝ)) (s : Fin 2) (k : Fin 3 → ℤ) :
    modeSpin s (cutoffPlaneWave S θ s k) := by
  filter_upwards [cutoffPlaneWave_ae S θ s k, planeWaveMode_ae S s k] with x h₁ h₂ hx
  rw [h₁, h₂]
  simp [sectorModeValue, spinWave, hx]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

/-- The smooth indicator function of the ball is one on the inner ball. -/
theorem countProfile_plateau (S' : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S') :
    ∀ x ∈ countWindow S' y (a/2), (countProfile_cartesian S' y ha).val x = 1 := by
  obtain ⟨_, L, _, left, _⟩ := Crowding.windowCutoff_lift S' y (by linarith : 0 ≤ 2*a) fit
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hp' : p ∈ closedBall y (2*a) := closedBall_subset_closedBall (by linarith) hp
  have near : p ∈ closedBall y a := by
    rw [mem_closedBall] at hp ⊢; linarith
  change (countProfile_cartesian S' y ha).val (greenProjection S' p) = 1
  rw [(countProfile_chart S' y ha L left (greenProjection S' p) 0).1,
    indicator_of_mem (mem_image_of_mem _ hp'), left p hp', ballCount_plateau y ha near]

namespace ShellAnchorData
variable {B : GibbsCell M β l hl} {y : Phys} {a : ℝ} {ha : 0 < a} {J : ℕ}

/-- The squared norm of a sum of four vectors is at most four times the sum of their squared
norms. -/
theorem norm_four_sq {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖(a+b)+(c+d)‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have h : ‖(a+b)+(c+d)‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
    calc _ ≤ ‖a+b‖ + ‖c+d‖ := norm_add_le _ _
      _ ≤ (‖a‖+‖b‖) + (‖c‖+‖d‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = _ := by ring
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖-‖b‖), sq_nonneg (‖a‖-‖c‖), sq_nonneg (‖a‖-‖d‖), sq_nonneg (‖b‖-‖c‖),
    sq_nonneg (‖b‖-‖d‖), sq_nonneg (‖c‖-‖d‖)]

end ShellAnchorData

end ThermalCrystals.Interacting
