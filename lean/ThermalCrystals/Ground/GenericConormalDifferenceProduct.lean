import ThermalCrystals.Ground.GenericConormalFiniteFlow
import ThermalCrystals.Ground.GenericConormalTestAction

/-! # Subtracting the native finite-volume product equations -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Laplacian
namespace ThermalCrystals.Ground.ColumnEngine
open private tagRow_integrable from ThermalCrystals.Ground.GenericConormalFormProduct
open private lap_support from ThermalCrystals.EuclideanWeyl
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] in
private theorem tag_test_integrable (E : Q →L[ℂ] H) (a : Q) (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (fun x => E (u x)) (fun j => du j)) (Z : ℝ)
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let f := fun x : Phys => inner ℂ (E a) (E (u x))
    Integrable (fun x => φ x • (‖x‖⁻¹ • f x)) μ ∧ Integrable (fun x => tagCoulombTest Z φ x • f x) μ := by
  intro f
  let L := innerSL ℂ (E a)
  have rhs := column_div_radius_memLp (E.comp_memLp u) (fun j => Lp.memLp (du j)) weak
  have mv := L.comp_memLp' (E.comp_memLp u)
  have mr := L.comp_memLp' rhs
  have h₂ := (mr.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hs.continuous hc
  have rad : Integrable (fun x : Phys => φ x • (‖x‖⁻¹ • f x)) μ := by
    exact h₂.congr (.of_forall fun x => congrArg (φ x • ·) (L.map_smul_of_tower _ _))
  have lap := (mv.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (weyl_laplacian_smooth hs).continuous (hc.of_isClosed_subset (isClosed_tsupport _) lap_support)
  refine ⟨rad,((lap.smul (-(1/2):ℝ)).sub (rad.smul Z)).congr (.of_forall fun x => ?_)⟩
  change (-(1/2):ℝ) • (Δ φ x • f x)-Z • (φ x • (‖x‖⁻¹ • f x))=tagCoulombTest Z φ x • f x
  simp only [tagCoulombTest,smul_smul,←sub_smul]
  congr 1;ring

omit [CompleteSpace Q] in
/-- The true difference of two weak chart equations. The changed pole contributes
positively to the residual, while the changed transverse/spectator form enters
negatively. The variations act on the *moved* column. The statement remains
valid at zero pole strength or zero scalar factor. -/
theorem tagFormEquation_difference {U : Set Phys} (ho : IsOpen U)
    (E : Q →L[ℂ] H) (F B : Phys → Form) (smoothF : ∀ f h, ContDiffOn ℝ ∞ (fun x => F x f h) U)
    (smoothB : ∀ f h, ContDiffOn ℝ ∞ (fun x => B x f h) U) {C₀ C₁ : ℝ}
    (capF : ∀ x∈U, ‖F x‖≤C₀) (capB : ∀ x∈U, ‖B x‖≤C₁)
    (Z Z' c : ℝ) (u v : Lp Q 2 μ) (du dv : Fin 3 → Lp H 2 μ)
    (h₀ : HasHilbertWeakGradient (fun x => E (u x)) (fun j => du j)) (h₁ : HasHilbertWeakGradient (fun x => E (v x)) (fun j => dv j))
    (S T : (Phys → ℝ) → Q → ℂ) (orig : TagFormEquation E U Z F u S) (moved : TagFormEquation E U Z' B v T) :
    TagFormEquation E U Z F (fun x : Phys => c • (v x-u x)) (fun φ a => c • (T φ a-S φ a+
      (Z'-Z) • (∫ x : Phys, φ x • (‖x‖⁻¹ • inner ℂ (E a) (E (v x))))-
      ∫ x : Phys, φ x • (B x-F x) a (v x))) := by
  intro φ hs hc hu a
  let z := fun (w : Lp Q 2 μ) (x : Phys) => inner ℂ (E a) (E (w x))
  let k := fun (Z : ℝ) (w : Lp Q 2 μ) (x : Phys) => tagCoulombTest Z φ x • z w x
  let f := fun (A : Phys → Form) (w : Lp Q 2 μ) (x : Phys) => φ x • A x a (w x)
  let p := fun x : Phys => φ x • (‖x‖⁻¹ • z v x)
  obtain ⟨_,ku⟩ := tag_test_integrable E a u du h₀ Z hs hc
  obtain ⟨pr,kv⟩ := tag_test_integrable E a v dv h₁ Z hs hc
  change Integrable (k Z v) μ at kv
  change Integrable p μ at pr
  have fu := tagRow_integrable ho F smoothF φ hs hc hu (fun x hx => capF x (hu hx)) a ((Lp.memLp u).locallyIntegrable (by norm_num))
  have fv := tagRow_integrable ho F smoothF φ hs hc hu (fun x hx => capF x (hu hx)) a ((Lp.memLp v).locallyIntegrable (by norm_num))
  have bv := tagRow_integrable ho B smoothB φ hs hc hu (fun x hx => capB x (hu hx)) a ((Lp.memLp v).locallyIntegrable (by norm_num))
  have shift : (∫ x : Phys, k Z' v x)=(∫ x : Phys, k Z v x)-(Z'-Z) • (∫ x : Phys, p x) := by
    rw [←integral_smul]
    change _=(∫ x : Phys, k Z v x)-(∫ x : Phys, ((Z'-Z) • p) x)
    rw [←integral_sub kv (pr.smul (Z'-Z))]
    apply integral_congr_ae (.of_forall fun x => ?_)
    change tagCoulombTest Z' φ x • z v x = tagCoulombTest Z φ x • z v x - (Z'-Z) • (φ x • (‖x‖⁻¹ • z v x))
    simp only [tagCoulombTest,smul_smul,←sub_smul];congr 1;ring
  have formDiff : (∫ x : Phys, φ x • (B x-F x) a (v x))=(∫ x, f B v x)-(∫ x, f F v x) := by
    rw [←integral_sub bv fv]
    exact integral_congr_ae (.of_forall fun x => by simp only [sub_apply,smul_sub])
  have kdiff : (∫ x : Phys, tagCoulombTest Z φ x • inner ℂ (E a) (E (c • (v x-u x))))=
      c • ((∫ x, k Z v x)-(∫ x, k Z u x)) := by
    rw [←integral_sub kv ku,←integral_smul]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [k,z,E.map_smul_of_tower,map_sub,←Complex.coe_smul,inner_smul_right,inner_sub_right,smul_eq_mul];ring
  have fdiff : (∫ x : Phys, φ x • F x a (c • (v x-u x)))=c • ((∫ x, f F v x)-(∫ x, f F u x)) := by
    rw [←integral_sub fv fu,←integral_smul]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.map_smul_of_tower,map_sub,←Complex.coe_smul,smul_eq_mul];ring
  have o := orig φ hs hc hu a
  have m := moved φ hs hc hu a
  change (∫ x, k Z u x)+(∫ x, f F u x)=S φ a at o
  change (∫ x, k Z' v x)+(∫ x, f B v x)=T φ a at m
  rw [shift] at m
  rw [kdiff,fdiff]
  dsimp only
  rw [←m,←o,formDiff,←smul_add]
  apply congrArg (c • ·)
  change _=(_-_+(Z'-Z) • (∫ x : Phys, p x))-_
  abel

end ThermalCrystals.Ground.ColumnEngine
