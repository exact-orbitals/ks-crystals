module

public import ThermalCrystals.Ground.NormingDetectionPair
public import ThermalCrystals.Ground.NormingFormMultiplier
public import ThermalCrystals.Ground.NormingPair

/-! # Uniform positive pairing for the norming test -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier SpectatorSymbol


/-- The weighted trace controls the two squared moments used
in truncating the source. Nonnegativity of both multipliers suffices. -/
theorem normingColumn_joint_moment {S : Lattice} {n : ℕ} (s m : SmoothMultiplier.Rep n) (u : ColumnSpace' S n)
    (hs : ∀ q, 0 ≤ s q) (hm : ∀ q, 0 ≤ m q) :
    ‖twoHoleColumnMult S s u‖^2+‖twoHoleColumnMult S m u‖^2≤‖twoHoleColumnMult S (s+m) u‖^2 := by
  have hi (x : ColumnSpace' S n) : Integrable (fun p => ‖x p‖^2) (twoTagColumnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp x)
  simp only [norm_sq_column]
  rw [←integral_add (hi _) (hi _)]
  apply integral_mono_ae ((hi _).add (hi _)) (hi _)
  filter_upwards [twoHoleColumnMult_ae s u,twoHoleColumnMult_ae m u,twoHoleColumnMult_ae (s+m) u]
    with p h1 h2 h3
  simp only [Pi.add_apply,h1,h2,h3,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,ContinuousMap.add_apply]
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg (hs p.2.2.2) (hm p.2.2.2)]) (sq_nonneg _)

end ThermalCrystals.Ground
