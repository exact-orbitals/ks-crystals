import ThermalCrystals.Ground.GenericConormalTestAction
import ThermalCrystals.Ground.PhysicalFrozenGraphFubini

/-! # Complex two-tag product-test readouts for the conormal equation -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open PhysicalBoundary
open private weakGradient_comp from ThermalCrystals.Ground.GenericConormalTagFormEquation
local notation "μ" => (volume : Measure Phys)
local notation "P" => Phys × Phys
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- For a complex Hilbert column, the integral over both tags equals the scalar
pairing with its curried physical section. The test is in the first slot, as in
the original complex frozen-form convention. -/
theorem conormal_tensor_pair {q : Phys → ℝ} {U : Phys → Lp H 2 μ} (b : Lp H 2 μ)
    {f : P → H} {v : Phys → H} (hU : ∀ᵐ x ∂μ, ⇑(U x) =ᵐ[μ] fun y => f (x,y))
    (hb : ⇑b =ᵐ[μ] v) (h : Integrable (fun z : P => inner ℂ (q z.1 • v z.2) (f z)) volume) :
    (∫ z : P, inner ℂ (q z.1 • v z.2) (f z))=∫ x : Phys, q x • inner ℂ b (U x) := by
  change (∫ z, inner ℂ (q z.1 • v z.2) (f z) ∂(volume : Measure Phys).prod volume)=_
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [hU] with x hx
  rw [L2.inner_def,←integral_smul]
  apply integral_congr_ae
  filter_upwards [hx,hb] with y fy vy
  rw [fy,vy,←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,←Complex.coe_smul,smul_eq_mul]

end ThermalCrystals.Ground.ColumnEngine
