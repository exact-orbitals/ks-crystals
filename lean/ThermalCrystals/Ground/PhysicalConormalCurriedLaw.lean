import ThermalCrystals.Ground.PhysicalConormalScalarRow

/-! # Complex Fubini for the original two-tag conormal equation -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open PhysicalBoundary
local notation "volX" => (volume : Measure Phys)
local notation "P" => Phys × Phys
variable {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 volX

private theorem test_const_right (q : Phys → ℝ) (a : ℝ) (f : Phys → ℂ) :
    (∫ x : Phys, q x • (a • f x))=(a:ℂ)*(∫ x : Phys, q x • f x) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by simp only [Complex.real_smul]; ring

private theorem test_pole (q : Phys → ℝ) (a : ℝ) (f : Phys → ℂ) :
    (∫ x : Phys, q x • ((a/‖x‖) • f x))=(a:ℂ)*(∫ x : Phys, q x • (‖x‖⁻¹ • f x)) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by simp only [Complex.real_smul,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]; ring

/-- An original signed two-tag test gives exactly the conormal scalar row, after
identifying the complex frozen form and the Cartesian representatives. Neither
the secondary gauge charge nor the primary charge has to be nonzero. -/
theorem conormal_scalar_row_of_joint {U : Set Phys} (ho : IsOpen U) (A : ConormalChartForm F U)
    (E : F →L[ℂ] H) (dy : Fin 3 → F →L[ℂ] H) (dr : F →L[ℂ] H)
    (u : Lp F 2 volX) (du : Fin 3 → Lp H 2 volX) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (Z ζ C : ℝ) {φ : Phys → ℝ} (sm : ContDiff ℝ ∞ φ) (comp : HasCompactSupport φ) (inside : tsupport φ⊆U) (v : F)
    (f b : P → K) (gx gy : Fin 3 → P → K) (p : Phys → K) (dp : Fin 3 → Phys → K) (Q : P → ℂ)
    (rep : ∀ᵐ x ∂volX, ⇑(E (u x)) =ᵐ[volX] fun y => f (x,y))
    (rx : ∀ i, ∀ᵐ x ∂volX, ⇑(du i x) =ᵐ[volX] fun y => gx i (x,y))
    (ry : ∀ i, ∀ᵐ x ∂volX, ⇑(dy i (u x)) =ᵐ[volX] fun y => gy i (x,y))
    (rb : ∀ᵐ x ∂volX, ⇑(dr (u x)) =ᵐ[volX] fun y => b (x,y))
    (test : ⇑(E v) =ᵐ[volX] p) (testY : ∀ i, ⇑(dy i v) =ᵐ[volX] dp i) :
    let t := fun z : P => φ z.1 • p z.2
    let X := fun (i : Fin 3) (z : P) => inner ℂ (fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • p z.2) (gx i z)
    let Y := fun (i : Fin 3) (z : P) => inner ℂ (φ z.1 • dp i z.2) (gy i z)
    let B := fun z : P => inner ℂ (t z) (ζ • b z)
    let V := fun z : P => inner ℂ (t z) ((Z/‖z.1‖) • f z)
    let M := fun z : P => inner ℂ (t z) (f z)
    let Ms := fun z : P => inner ℂ (t z) ((ζ^2/2) • f z)
    (∀ i, Integrable (X i) volume ∧ Integrable (Y i) volume) →
    Integrable B volume → Integrable V volume → Integrable M volume → Integrable Ms volume →
    (∫ x : Phys, φ x • A.val x v (u x))=(∫ z, Q z)+(C:ℂ)*(∫ z, M z) →
    (2:ℂ)⁻¹*(∑ i, ∫ z, X i z)+(2:ℂ)⁻¹*(∑ i, ∫ z, Y i z)+(∫ z, Q z)+(∫ z, B z)-(∫ z, V z)-(∫ z, Ms z)=0 →
    tagFormRow E Z (A.addConstant ho (angularTransverseForm E dy dr ζ (C+ζ^2/2))).val u φ v=0 := by
  intro t X Y B V M Ms grad ib iv im ims form zero
  have xread (i : Fin 3) := conormal_tensor_pair (q:=fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))
    (U:=fun x => du i x) (E v) (rx i) test (grad i).1
  have yread (i : Fin 3) := conormal_tensor_pair (q:=φ) (U:=fun x => dy i (u x)) (dy i v) (ry i) (testY i) (grad i).2
  have bd := (conormal_tensor_pair_right (q:=φ) (a:=fun _ => ζ) (U:=fun x => dr (u x)) (E v) rb test ib).trans
    (test_const_right φ ζ _)
  have vo := (conormal_tensor_pair_right (q:=φ) (a:=fun x => Z/‖x‖) (U:=fun x => E (u x)) (E v) rep test iv).trans
    (test_pole φ Z _)
  have mo := conormal_tensor_pair (q:=φ) (U:=fun x => E (u x)) (E v) rep test im
  have ms := (conormal_tensor_pair_right (q:=φ) (a:=fun _ => ζ^2/2) (U:=fun x => E (u x)) (E v) rep test ims).trans
    (test_const_right φ (ζ^2/2) _)
  rw [conormal_scalar_row_expanded ho A E dy dr u du weak Z ζ _ sm comp inside v,form]
  change (2:ℂ)⁻¹*(∑ i, ∫ z, X i z)+(2:ℂ)⁻¹*(∑ i, ∫ z, Y i z)+(∫ z, Q z)+(∫ z, B z)-(∫ z, V z)-(∫ z, Ms z)=0 at zero
  have xx : ∀ i, (∫ z, X i z)=_ := xread
  have yy : ∀ i, (∫ z, Y i z)=_ := yread
  simp_rw [xx,yy] at zero
  rw [show (∫ z, B z)=_ from bd,show (∫ z, V z)=_ from vo,show (∫ z, Ms z)=_ from ms] at zero
  rw [show (∫ z, M z)=_ from mo,Complex.ofReal_add]
  linear_combination zero

end ThermalCrystals.Ground.ColumnEngine
