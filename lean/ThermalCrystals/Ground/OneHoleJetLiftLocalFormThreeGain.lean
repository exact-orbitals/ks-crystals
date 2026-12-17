import ThermalCrystals.Ground.OneHoleJetLiftLocalSignedTop
import ThermalCrystals.Ground.OneHoleJetLiftLocalFormEnergy

/-! # An H³ estimate at the input field power

Only the drift and cutoff remainder is differentiated by moving one
difference to the test. For the regular source keep the two signed
form differences and pay their lower columns at the same gate.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private form_gradient_le form_transverse_le from
  ThermalCrystals.Ground.OneHoleJetLiftLocalFormEnergy
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem step_add (e : Phys) (h : ℝ) (f g : Column 3 H) :
    difference e h (f+g) = difference e h f + difference e h g := by
  unfold difference
  rw [map_add,add_sub_add_comm,smul_add]

private theorem real_column_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f g v : Column 3 V) :
    inner ℝ (f + g) v = inner ℝ f v + inner ℝ g v :=
  inner_add_left (𝕜 := ℝ) f g v

private theorem real_column_abs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f v : Column 3 V) : |inner ℝ f v| ≤ ‖f‖ * ‖v‖ :=
  abs_real_inner_le_norm f v

private theorem signed_back (I : F →L[ℝ] H) (z : energyGraph 3 I) (g : Column 3 H)
    (i : Fin 3) (h : ℝ) {R : ℝ} (rem : ‖g‖ ≤ R) :
    inner ℝ (difference (EuclideanSpace.single i (1:ℝ)) h g) (energyValue I z) ≤
      (1/4:ℝ)*‖z‖^2 + 4*R^2 := by
  rw [difference_adjoint]
  refine (neg_le_abs _).trans ((real_column_abs g (difference _ (-h) (energyValue I z))).trans ?_)
  refine (mul_le_mul rem ((difference_norm_le _ _ (energyValue_gradient I z) i (-h)).trans
    (form_gradient_le I z i)) (norm_nonneg _) ((norm_nonneg _).trans rem)).trans ?_
  linarith only [sq_nonneg (‖z‖/2 - 2*R)]

end ThermalCrystals.Ground.LiftRegularity
