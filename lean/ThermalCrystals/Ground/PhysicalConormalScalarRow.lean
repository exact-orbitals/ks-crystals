import ThermalCrystals.Ground.GenericConormalMaskedAction
import ThermalCrystals.Ground.PhysicalConormalTensorReadout

/-! # The complete conormal scalar row on its original real product test -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private form_tensor_value pole_tensor_value from ThermalCrystals.Ground.GenericConormalMaskedAction
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "μ" => (volume : Measure Phys)

omit [TopologicalSpace.SeparableSpace H] in
/-- Tensor testing of the full spectator, transverse kinetic, drift and mass terms
has exactly the same sign and normalization as the native conormal row. -/
theorem conormal_scalar_energy_eq {U : Set Phys} (ho : IsOpen U) (A : ConormalChartForm F U)
    (E : F →L[ℂ] H) {n : ℕ} (dy : Fin n → F →L[ℂ] H) (dr : F →L[ℂ] H)
    (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (Z ζ κ : ℝ) {φ : Phys → ℝ} (sm : ContDiff ℝ ∞ φ) (comp : HasCompactSupport φ) (inside : tsupport φ⊆U) (f : F) :
    tagFormRow E Z (A.addConstant ho (angularTransverseForm E dy dr ζ κ)).val u φ f=
      angularPhysicalAction A.val E dy dr u du Z ζ κ (realChartTensor E sm comp f) := by
  let p := realChartTensor E sm comp f
  have val := (realChartTensor_spec E sm comp f).1
  have off : ∀ᵐ x ∂μ, x∉U → p.1 x=0 := val.mono fun x hx out => by
    rw [show p.1 x=φ x • f from hx,image_eq_zero_of_notMem_tsupport (fun mem => out (inside mem)),zero_smul]
  have w := chartWeakGradient_congr_ae weak (E.coeFn_compLp u) (fun _ => .rfl)
  have tag := (conormalTagPair_realChart E Z u du w sm comp f).1
  rw [angularPhysicalAction_total_form ho A E dy dr u du Z ζ κ p off,←tag]
  exact congrArg₂ (·+·) rfl (form_tensor_value _ u p.1 φ f val).symm

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- A bounded physical form-coordinate map acting on the tensor leaves the real
scalar outside the nested Hilbert pairing. -/
theorem conormal_tensor_component (B E D : F →L[ℂ] H) (u : Lp F 2 μ) {φ : Phys → ℝ}
    (sm : ContDiff ℝ ∞ φ) (comp : HasCompactSupport φ) (v : F) :
    inner ℂ (E.compLp (realChartTensor B sm comp v).1) (D.compLp u)=
      ∫ x : Phys, φ x • inner ℂ (E v) (D (u x)) := by
  let p := realChartTensor B sm comp v
  have val := (realChartTensor_spec B sm comp v).1
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [E.coeFn_compLp p.1,D.coeFn_compLp u,val] with x ep du pt
  rw [ep,du,pt,E.map_smul_of_tower]
  rw [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,←Complex.coe_smul,smul_eq_mul]

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The first-tag derivative in the tested graph uses the differentiated scalar
tensor, with its original complex test-slot convention. -/
theorem conormal_tensor_x (E : F →L[ℂ] H) (u : Lp H 2 μ) {φ : Phys → ℝ}
    (sm : ContDiff ℝ ∞ φ) (comp : HasCompactSupport φ) (v : F) (j : Fin 3) :
    inner ℂ ((realChartTensor E sm comp v).2 j) u=∫ x : Phys, fderiv ℝ φ x (EuclideanSpace.single j 1) • inner ℂ (E v) (u x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(realChartTensor_spec E sm comp v).2 j] with x hx
  rw [hx,←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,←Complex.coe_smul,smul_eq_mul]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Fubini for the two-tag matrix element when the first-coordinate multiplier
acts on the state side. This applies directly to Z/|x| as well as to the gauge
mass and the drift coefficient, without dividing by their possibly zero value. -/
theorem conormal_tensor_pair_right {a q : Phys → ℝ} {U : Phys → Lp H 2 μ} (b : Lp H 2 μ)
    {f : Phys × Phys → H} {v : Phys → H} (hU : ∀ᵐ x ∂μ, ⇑(U x) =ᵐ[μ] fun y => f (x,y))
    (hb : ⇑b =ᵐ[μ] v) (h : Integrable (fun z : Phys × Phys => inner ℂ (q z.1 • v z.2) (a z.1 • f z)) volume) :
    (∫ z : Phys × Phys, inner ℂ (q z.1 • v z.2) (a z.1 • f z))=∫ x : Phys, q x • (a x • inner ℂ b (U x)) := by
  have rep : ∀ᵐ x ∂μ, ⇑(a x • U x) =ᵐ[μ] fun y => a x • f (x,y) := hU.mono fun x hx =>
    (Lp.coeFn_smul (a x) (U x)).trans (hx.mono fun _ e => congrArg ((a x) • ·) e)
  have pair := conormal_tensor_pair (q:=q) (U:=fun x => a x • U x) (f:=fun z => a z.1 • f z) b rep hb h
  refine pair.trans ?_
  apply integral_congr_ae
  exact .of_forall fun x => congrArg ((q x) • ·) (by
    have e : ((a x:ℝ):ℂ) • U x = a x • U x := Complex.coe_smul ..
    rw [←e,inner_smul_right,Complex.real_smul] :
      inner ℂ b (a x • U x)=a x • inner ℂ b (U x))

omit [TopologicalSpace.SeparableSpace H] in
/-- The conormal row in its six scalar physical terms. All vectors are read from
the original x or y weak-gradient classes on a real product test. -/
theorem conormal_scalar_row_expanded {U : Set Phys} (ho : IsOpen U) (A : ConormalChartForm F U)
    (E : F →L[ℂ] H) {n : ℕ} (dy : Fin n → F →L[ℂ] H) (dr : F →L[ℂ] H)
    (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (Z ζ κ : ℝ) {φ : Phys → ℝ} (sm : ContDiff ℝ ∞ φ) (comp : HasCompactSupport φ) (inside : tsupport φ⊆U) (v : F) :
    tagFormRow E Z (A.addConstant ho (angularTransverseForm E dy dr ζ κ)).val u φ v =
      (2:ℂ)⁻¹*(∑ i, ∫ x : Phys, fderiv ℝ φ x (EuclideanSpace.single i 1) • inner ℂ (E v) (du i x)) +
      (2:ℂ)⁻¹*(∑ i, ∫ x : Phys, φ x • inner ℂ (dy i v) (dy i (u x))) +
      (∫ x : Phys, φ x • A.val x v (u x)) +
      (ζ:ℂ)*(∫ x : Phys, φ x • inner ℂ (E v) (dr (u x))) -
      (Z:ℂ)*(∫ x : Phys, φ x • (‖x‖⁻¹ • inner ℂ (E v) (E (u x)))) -
      (κ:ℂ)*(∫ x : Phys, φ x • inner ℂ (E v) (E (u x))) := by
  rw [conormal_scalar_energy_eq ho A E dy dr u du weak Z ζ κ sm comp inside v]
  let p := realChartTensor E sm comp v
  have value := (realChartTensor_spec E sm comp v).1
  have xeq (i : Fin 3) := conormal_tensor_x E (du i) sm comp v i
  have yeq (i : Fin n) := conormal_tensor_component E (dy i) (dy i) u sm comp v
  unfold angularPhysicalAction
  rw [form_tensor_value A.val u p.1 φ v value,pole_tensor_value E u p.1 φ v value,
    conormal_tensor_component E E dr u sm comp v,conormal_tensor_component E E E u sm comp v]
  simp only [xeq,yeq]

end ThermalCrystals.Ground.ColumnEngine
