import ThermalCrystals.Ground.PhysicalDilationUnmaskedTensor
import ThermalCrystals.Ground.PhysicalConormalWindowChart

/-! # Localized Hilbert norms from actual two-tag window integrals -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal BoundedContinuousFunction
namespace ThermalCrystals.Ground
open LiftRegularity
local notation "μ" => (volume : Measure Phys)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem column_enorm_sq (v : Column 3 H) : ‖v‖ₑ^2 = ∫⁻ x, ‖v x‖ₑ^2 ∂μ := by
  rw [Lp.eNorm_def]
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p:=(2:NNReal)) (by norm_num) (Lp.aestronglyMeasurable v)

private theorem single_cut_cost (η : Cutoff 3) (M : H→L[ℝ] H) (u : Column 3 H) {X : Set Phys}
    (mX : MeasurableSet X) (supp : tsupport η⊆X) (A : ℝ≥0∞) (hA : A≠⊤) (cap : ∀ x : Phys, ‖η x‖ₑ^2≤A) :
    ‖tagMaskedColumn η M u‖ₑ^2 ≤ A * ∫⁻ x in X, ‖M (u x)‖ₑ^2 ∂μ := by
  rw [column_enorm_sq,←lintegral_indicator mX,←lintegral_const_mul' _ _ hA]
  apply lintegral_mono_ae
  filter_upwards [tagMaskedColumn_ae η M u] with x eq
  rw [eq]
  by_cases hx : x∈X
  · rw [indicator_of_mem hx,eNorm_smul,mul_pow]
    exact mul_le_mul_left (cap x) _
  · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun h => hx (supp h)),zero_smul,eNorm_zero,zero_pow (by decide),mul_zero]

private theorem single_plateau_lower (η : Cutoff 3) (T : H→L[ℝ]H) (v : Column 3 H)
    {X : Set Phys} (mX : MeasurableSet X) (plateau : EqOn η 1 X) :
    (∫⁻ x in X, ‖T (v x)‖ₑ^2 ∂μ) ≤ ‖tagMaskedColumn η T v‖ₑ^2 := by
  rw [column_enorm_sq]
  apply le_trans _ (setLIntegral_le_lintegral X _)
  apply lintegral_mono_ae
  apply (ae_restrict_iff' mX).2
  filter_upwards [tagMaskedColumn_ae η T v] with x eq hx
  rw [eq,show η x=1 from plateau hx,one_smul]

end ThermalCrystals.Ground
