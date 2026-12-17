import ThermalCrystals.Ground.OneHoleJetLiftLocalFivePole

/-! # Puncture extension of the physical drift through order three

Each ordered Leibniz term is square integrable before the weak gradient
is extended at the origin. No radial condition is imposed on the row.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private splits splits_length term from ThermalCrystals.Ground.HilbertSobolevCutoff
open private coeff_measurable from ThermalCrystals.Ground.LiftDriftSubcritical
open private bounded_sum from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private pole_one pole_coord axis_read from
  ThermalCrystals.Ground.OneHoleJetLiftLocalFivePole

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
variable {A B D T : ℝ}

private theorem local_drift_term (Z : ℝ) (j : Fin 3) (a : List (Fin 3)) {v : Phys → H}
    (m : MemLp v 2 volume) (pole : OneHoleLocalPole a.length (jetColumn v) T) :
    let f := fun x => hardyCartesianDerivative (liftDriftComponent Z j) a x • v x
    MemLp f 2 volume ∧ ‖jetColumn f‖ ≤ liftDriftConstant Z j a * T := by
  intro f
  obtain ⟨y,b,r⟩ := pole
  let C := liftDriftConstant Z j a
  have hC : 0 ≤ C := (liftDriftComponent_derivative_bound Z j a).choose_spec.1
  have meas : AEStronglyMeasurable f volume :=
    (coeff_measurable Z j a (by decide)).smul m.aestronglyMeasurable
  have dom : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * ‖y x‖ := by
    filter_upwards [r,jetColumn_ae m,volume.ae_ne (0:Phys)] with x e h hx
    unfold f
    rw [e,h,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg
      (pow_nonneg (inv_nonneg.mpr (norm_nonneg x)) a.length),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((liftDriftComponent_derivative_bound Z j a).choose_spec.2 x hx) (norm_nonneg _)
  have mf : MemLp f 2 volume := ((Lp.memLp y).norm.const_mul C).mono' meas dom
  refine ⟨mf,le_trans ?_ (mul_le_mul_of_nonneg_left b hC)⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [jetColumn_ae mf,dom] with x h e
  rwa [h]

end LiftRegularity
end ThermalCrystals.Ground
