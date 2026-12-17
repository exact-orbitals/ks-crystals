import ThermalCrystals.Ground.SmearMoment
import ThermalCrystals.Ground.NormingFormMultiplier
import ThermalCrystals.Ground.GenericAngularSupportedFibre

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal

namespace ThermalCrystals.Ground
attribute [local instance] InnerProductSpace.complexToReal

/-- A diagonal energy cap on the original column suffices. Pull the column
through the measurable inverse of the evaluation, then smear in the form space. -/
theorem NormingFormRealization.smear_lift
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] {D : Set H} {B : H → H → ℂ}
    (Q : NormingFormRealization.{0,0} H D B) (inj : Function.Injective Q.evaluation)
    (hK : MemLp K 2 μ) {F : X → H} (hF : MemLp F 2 μ)
    (dom : ∀ᵐ x ∂μ, F x ∈ D) {C : ℝ} (hC : 0 ≤ C)
    (cap : (∫⁻ x, ENNReal.ofReal (B (F x) (F x)).re ∂μ) ≤ ENNReal.ofReal C) :
    ∃ z : Q.Carrier, Q.evaluation z = (∫ x, K x • F x ∂μ) ∧
      ‖z‖ ≤ Real.sqrt C * Real.sqrt (∫ x, ‖K x‖ ^ 2 ∂μ) := by
  let : SeparableSpace Q.Carrier :=
    ColumnEngine.TransverseDomain.separable_of_embedding Q.evaluation inj
  let : MeasurableSpace Q.Carrier := borel _
  let : BorelSpace Q.Carrier := ⟨rfl⟩
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  have emb : MeasurableEmbedding Q.evaluation := Q.evaluation.continuous.measurableEmbedding inj
  let G := fun x => emb.invFun (F x)
  have gm : AEStronglyMeasurable G μ :=
    (emb.measurable_invFun.comp_aemeasurable hF.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have ev : ∀ᵐ x ∂μ, Q.evaluation (G x) = F x := by
    filter_upwards [dom] with x hx
    exact emb.leftInverse_invFun.rightInvOn_range (show F x ∈ range Q.evaluation by rwa [Q.range_eq])
  have mass : (∫⁻ x, ‖G x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) cap
    filter_upwards [ev] with x hx
    have eq := Q.represents (G x) (G x)
    rw [hx] at eq
    have diag : (inner ℂ (G x) (G x)).re = ‖G x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← eq, diag, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hg := (memLp_two_iff_lintegral gm).mpr (mass.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨∫ x, K x • G x ∂μ, ?_, norm_smear_le hK hg hC mass⟩
  have hi : Integrable (fun x => K x • G x) μ :=
    memLp_one_iff_integrable.mp (hK.smul hg)
  rw [← Q.evaluation.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [ev] with x hx
  exact (Q.evaluation.map_smul_of_tower (K x) (G x)).trans (congrArg (K x • ·) hx)

end ThermalCrystals.Ground
