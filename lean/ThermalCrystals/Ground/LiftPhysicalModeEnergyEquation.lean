import ThermalCrystals.Ground.LiftTensorEnergyEquation
import ThermalCrystals.Ground.LiftPhysicalCartesianEquation

/-! # The mixed-energy equation for one projected physical harmonic -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local instance mixedPhysicalRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem readKinetic {n : ℕ} (φ : Space n → ℝ) (s : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ)
    (g : Fin n → Column n H) (v : H) :
    inner ℝ (modeKinetic φ (fun i => g i)) v = ∑ i, inner ℝ
      (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • g i x) v := by
  let p := fun (i : Fin n) x => fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))
  have mc (i : Fin n) : MemLp (p i) 2 volume :=
    ((s.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (c.fderiv_apply ℝ _)
  have mi (i : Fin n) : Integrable (fun x => p i x • g i x) :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).memLp_of_bilin 1 (mc i) (Lp.memLp (g i)))
  change inner ℝ (∫ x, ∑ i, p i x • g i x) v=_
  rw [integral_finsetSum _ (fun i _ => mi i),sum_inner]

private theorem test_real_column {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
      {f : PartialWaveSpace d → K} (m : MemLp f 2 volume) (φ : PartialWaveSpace d → ℝ) :
      (∫ x, φ x • jetColumn f x) = ∫ x, φ x • f x :=
    integral_congr_ae ((jetColumn_ae m).mono (fun x hx => congrArg (φ x • ·) hx))

end ThermalCrystals.Ground.LiftRegularity
