module

public import ThermalCrystals.Ground.ConormalMaskedAction
public import ThermalCrystals.Ground.ProductEnergyTest
public import ThermalCrystals.Ground.NormingExteriorForm
public import ThermalCrystals.Ground.TwoHoleFormChart
public import ThermalCrystals.Ground.TwoHoleMultiplierJets
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import ThermalCrystals.Ground.NormingFormMultiplier
public import ThermalCrystals.Ground.LiftSecondTagForm
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.UniformSpace.Equiv
public import ThermalCrystals.Ground.AngularPrimaryKinetic

/-! The scalar product test gives the conormal equation with the spectator, transverse kinetic,
drift and mass terms. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "μ" => (volume : Measure Phys)

omit [TopologicalSpace.SeparableSpace H] in
/-- Tensor testing of the full spectator, transverse kinetic, drift and mass terms
has exactly the same sign and normalization as the conormal equation. -/
theorem conormal_scalar_energy_eq {U : Set Phys} (ho : IsOpen U) (A : ConormalChartForm F U)
    (E : F →L[ℂ] H) {n : ℕ} (dy : Fin n → F →L[ℂ] H) (dr : F →L[ℂ] H)
    (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (Z ζ κ : ℝ) {φ : Phys → ℝ} (sm : ContDiff ℝ ∞ φ) (comp : HasCompactSupport φ) (inside : tsupport φ⊆U) (f : F) :
    tagFormRow E Z (A.addConstant ho (angularTransverseForm E dy dr ζ κ)).val u φ f=
      angularAction A.val E dy dr u du Z ζ κ (realChartTensor E sm comp f) := by
  let p := realChartTensor E sm comp f
  have val := (realChartTensor_spec E sm comp f).1
  have off : ∀ᵐ x ∂μ, x∉U → p.1 x=0 := val.mono fun x hx out => by
    rw [show p.1 x=φ x • f from hx,image_eq_zero_of_notMem_tsupport (fun mem => out (inside mem)),zero_smul]
  have w := chartWeakGradient_congr_ae weak (E.coeFn_compLp u) (fun _ => .rfl)
  have tag := (conormalTagPair_realChart E Z u du w sm comp f).1
  rw [angularAction_total_form ho A E dy dr u du Z ζ κ p off,←tag]
  exact congrArg₂ (·+·) rfl (form_tensor_value _ u p.1 φ f val).symm

end ThermalCrystals.Ground.ColumnRegularity
