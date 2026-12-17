import ThermalCrystals.Ground.TwoHoleTailYQuotientRow
import ThermalCrystals.Ground.GenericAngularOriginalForm

/-!
# The y-difference form

`yQuotientForm` joins the two pairings of a y-difference quotient into one form,

  `yQuotientForm Fm c S S' x (a, w) = c • (Fm x (a, S w) − Fm x (S' a, w))`

(`yQuotientForm_apply`).
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- The y-difference form: `c • (Fm x (a, S w) − Fm x (S' a, w))`. -/
def yQuotientForm (Fm : Phys → F →L⋆[ℂ] F →L[ℂ] ℂ) (c : ℝ) (S S' : F →L[ℂ] F) (x : Phys) :
    F →L⋆[ℂ] F →L[ℂ] ℂ :=
  (c : ℂ) • (((ContinuousLinearMap.compL ℂ F F ℂ).flip S).comp (Fm x) - (Fm x).comp S')

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] in
theorem yQuotientForm_apply (Fm : Phys → F →L⋆[ℂ] F →L[ℂ] ℂ) (c : ℝ) (S S' : F →L[ℂ] F) (x : Phys) (a w : F) :
    yQuotientForm Fm c S S' x a w = (c : ℂ) • (Fm x a (S w) - Fm x (S' a) w) := by
  simp [yQuotientForm]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- A bounded chart form paired with a real test and an `L²` column is integrable. -/
theorem chartForm_test_integrable {U : Set Phys} (Fm : ConormalChartForm F U) (mU : MeasurableSet U)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ U) (a : F) (v : Lp F 2 μ) :
    Integrable (fun x => φ x • Fm.val x a (v x)) μ := by
  obtain ⟨C, hC, jet⟩ := Fm.bound 0
  have cap (x : Phys) (hx : x ∈ U) (f h : F) : ‖Fm.val x f h‖ ≤ C*‖f‖*‖h‖ := by
    simpa only [norm_iteratedFDeriv_zero] using jet 0 le_rfl x hx f h
  let r := realChartTensor (ContinuousLinearMap.id ℂ F) hs hc a
  have val := (realChartTensor_spec (ContinuousLinearMap.id ℂ F) hs hc a).1
  have off : ∀ᵐ x ∂μ, x ∉ U → r.1 x = 0 := val.mono fun x hx out => by
    rw [show r.1 x = φ x • a from hx, image_eq_zero_of_notMem_tsupport (fun mem => out (hu mem)), zero_smul]
  have i := chartForm_pair_integrable_left Fm.val mU (fun f h => (Fm.smooth f h).continuousOn) cap r.1 v off
  refine i.congr ?_
  filter_upwards [val] with x hx
  rw [show r.1 x = φ x • a from hx]
  simp [← Complex.coe_smul]

end ThermalCrystals.Ground.ColumnEngine
