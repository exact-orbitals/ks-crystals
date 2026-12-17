import ThermalCrystals.Ground.GenericConormalDifferenceProduct
import ThermalCrystals.Ground.GenericConormalSupportedDifference
import ThermalCrystals.Ground.GenericAngularMaskedCore

/-! # The finite conormal quotient of the original masked chart equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private flow_test from ThermalCrystals.Ground.GenericConormalFlowEquation
open private nonsingular from ThermalCrystals.Ground.GenericConormalFlowProbes
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- The original unintegrated-in-spectator input evaluated on a compact scalar product test. -/
def tagFormRow (E : Q →L[ℂ] H) (Z : ℝ) (F : Phys → Form) (u : Phys → Q) (φ : Phys → ℝ) (a : Q) :=
  (∫ x : Phys, tagCoulombTest Z φ x • ⟪E a,E (u x)⟫_ℂ) + (∫ x : Phys, φ x • F x a (u x))

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem tagFormRow_congr (E : Q →L[ℂ] H) (Z : ℝ) (F : Phys → Form) {u v : Phys → Q}
    (same : u =ᵐ[μ] v) (φ : Phys → ℝ) (f : Q) : tagFormRow E Z F u φ f=tagFormRow E Z F v φ f := by
  apply congrArg₂ (·+·) <;> apply integral_congr_ae <;> filter_upwards [same] with x hx <;> rw [hx]

namespace ConormalGenerator

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem pullColumn_comp (V : ConormalGenerator) (t : ℝ) (E : Q →L[ℂ] H) (u : Lp Q 2 μ) :
    E.compLp (V.pullColumn t u)=V.pullColumn t (E.compLp u) := by
  apply Lp.ext
  filter_upwards [E.coeFn_compLp (V.pullColumn t u),V.pullColumn_ae t u,V.pullColumn_ae t (E.compLp u),
    (nonsingular V t).ae (E.coeFn_compLp u)] with x he hv hp h
  rw [he,hv,hp,h]

omit [CompleteSpace Q] in
/-- The exact finite-step product law for the original column on the overlap.
It is local in the tested equation and requires no global support bound. -/
theorem physical_quotient_law {U : Set Phys} (ho : IsOpen U) (E : Q →L[ℂ] H) (F : ConormalChartForm Q U)
    (V : ConormalGenerator) (t : ℝ) (Z : ℝ)
    (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (D : Q → Prop) (S : (Phys → ℝ) → Q → ℂ)
    (orig : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U →
      ∀ f, D f → tagFormRow E Z F.val u φ f=S φ f) :
    let v := V.pullColumn t u
    let q := ((t:ℂ)⁻¹) • (v-u)
    E.compLp q∈physicalH1 H ∧
      ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U ∩ V.flow t ⁻¹' U →
        ∀ f, D f → tagFormRow E Z F.val q φ f =
          t⁻¹ • ((V.scale t)⁻¹ • S (φ ∘ V.flow (-t)) f-S φ f+
            (V.scale t*Z-Z) • (∫ x : Phys, φ x • (‖x‖⁻¹ • ⟪E f,E (v x)⟫_ℂ))-
            ∫ x : Phys, φ x • (((((V.scale t)^2 : ℝ):ℂ) • F.val (V.flow t x))-F.val x) f (v x)) := by
  intro v q
  let full := tagFormRow E Z F.val u
  have base : TagFormEquation E U Z F.val u full := fun _ _ _ _ _ => rfl
  have weak' := chartWeakGradient_congr_ae weak (E.coeFn_compLp u) (fun _ => .rfl)
  obtain ⟨v',dv,move,_,ww,_,row⟩ := V.finite_flow_graph_equation t E Z F.val u du weak' full base
  have same : v'=v := Lp.ext (move.trans (V.pullColumn_ae t u).symm)
  subst v'
  have dvw := chartWeakGradient_congr_ae ww (Filter.EventuallyEq.symm (E.coeFn_compLp v)) (fun _ => .rfl)
  have link : E.compLp q=((t:ℂ)⁻¹) • (V.pullColumn t (E.compLp u)-E.compLp u) := by
    change (E.compLpL 2 μ) _=_
    rw [map_smul,map_sub]
    change _ • (E.compLp (V.pullColumn t u)-E.compLp u)=_
    rw [V.pullColumn_comp]
  have mem : E.compLp q ∈ physicalH1 H := by
    rw [link,←V.pullColumn_comp]
    exact (physicalH1 H).smul_mem _ ((physicalH1 H).sub_mem ⟨dv,dvw⟩ ⟨du,weak⟩)
  refine ⟨mem,?_⟩
  let U' := U∩V.flow t ⁻¹' U
  let B := fun x => ((((V.scale t)^2 : ℝ):ℂ) • F.val (V.flow t x))
  have flowSmooth : ContDiff ℝ ∞ (V.flow t) := by
    have h : ContDiff ℝ ∞ (V.flowMap t) := (V.flowMap t).contDiff
    rwa [show V.flow t = ⇑(V.flowMap t) from funext (fun x => (V.flowMap_apply t x).symm)]
  have op : IsOpen U' := ho.inter (ho.preimage flowSmooth.continuous)
  obtain ⟨C,hC,jet⟩ := F.bound 0
  have cap (x : Phys) (hx : x∈U) : ‖F.val x‖≤C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro f
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    simpa only [norm_iteratedFDeriv_zero] using jet 0 le_rfl x hx f a
  have bs (f a : Q) : ContDiffOn ℝ ∞ (fun x => B x f a) U' := by
    change ContDiffOn ℝ ∞ (fun x => (((V.scale t)^2:ℝ):ℂ) * F.val (V.flow t x) f a) U'
    exact contDiffOn_const.mul ((F.smooth f a).comp flowSmooth.contDiffOn (fun _ h => h.2))
  have bc (x : Phys) (hx : x∈U') : ‖B x‖≤‖(((V.scale t)^2:ℝ):ℂ)‖*C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    change ‖(((V.scale t)^2:ℝ):ℂ) * F.val (V.flow t x) f a‖≤_
    rw [norm_mul]
    have h := ((F.val (V.flow t x) f).le_opNorm a).trans (mul_le_mul_of_nonneg_right
      (((F.val (V.flow t x)).le_opNorm f).trans (mul_le_mul_of_nonneg_right (cap _ hx.2) (norm_nonneg f))) (norm_nonneg a))
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have law := tagFormEquation_difference op E F.val B (fun f a => (F.smooth f a).mono inter_subset_left) bs
    (fun x hx => cap x hx.1) bc Z (V.scale t*Z) t⁻¹ u v du dv weak' ww full _
    (fun φ s c h f => base φ s c (h.trans inter_subset_left) f) (fun φ s c h f => row φ s c (h.trans inter_subset_right) f)
  have quotient : ⇑q =ᵐ[μ] fun x => t⁻¹ • (v x-u x) := by
    filter_upwards [Lp.coeFn_smul ((t:ℂ)⁻¹) (v-u),Lp.coeFn_sub v u] with x hc hs
    simpa only [q,Pi.smul_apply,Pi.sub_apply,←Complex.ofReal_inv,Complex.coe_smul,hs] using hc
  intro φ hs hc inside f hf
  obtain ⟨sm,cp,subset⟩ := flow_test V t φ hs hc (inside.trans inter_subset_right)
  rw [tagFormRow_congr E Z F.val quotient]
  exact (law φ hs hc inside f).trans (by dsimp only; rw [show full φ f=S φ f from orig φ hs hc (inside.trans inter_subset_left) f hf,
    show full (φ ∘ V.flow (-t)) f=S _ f from orig _ sm cp subset f hf])

omit [CompleteSpace Q] in
/-- At every finite step the actual normalized quotient belongs to the ordinary
kinetic H¹ graph. Its ambient mass is bounded uniformly in that step from the
original gradient. On the overlap of the two charts it satisfies the exact
divided-difference law on the original, possibly nondense, spectator test set. -/
theorem physical_quotient {U : Set Phys} (ho : IsOpen U) (E : Q →L[ℂ] H) (F : ConormalChartForm Q U)
    (V : ConormalGenerator) {t R : ℝ} (ht : |t|≤1) (hR : 0≤R) (Z : ℝ)
    (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (off : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R → E.compLp u x=0)
    (D : Q → Prop) (S : (Phys → ℝ) → Q → ℂ)
    (orig : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U →
      ∀ f, D f → tagFormRow E Z F.val u φ f=S φ f) :
    let v := V.pullColumn t u
    let q := ((t:ℂ)⁻¹) • (v-u)
    E.compLp q∈physicalH1 H ∧
      ‖E.compLp q‖ ≤ Real.sqrt ((Real.exp 1)^3)*R*(∑ j, ‖V.coeff j‖*‖du j‖) ∧
      ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U ∩ V.flow t ⁻¹' U →
        ∀ f, D f → tagFormRow E Z F.val q φ f =
          t⁻¹ • ((V.scale t)⁻¹ • S (φ ∘ V.flow (-t)) f-S φ f+
            (V.scale t*Z-Z) • (∫ x : Phys, φ x • (‖x‖⁻¹ • ⟪E f,E (v x)⟫_ℂ))-
            ∫ x : Phys, φ x • (((((V.scale t)^2 : ℝ):ℂ) • F.val (V.flow t x))-F.val x) f (v x)) := by
  intro v q
  obtain ⟨mem,law⟩ := V.physical_quotient_law ho E F t Z u du weak D S orig
  have link : E.compLp q=((t:ℂ)⁻¹) • (V.pullColumn t (E.compLp u)-E.compLp u) := by
    change (E.compLpL 2 μ) _=_
    rw [map_smul,map_sub]
    exact congrArg (((t:ℂ)⁻¹) • ·) (congrArg (·-E.compLp u) (V.pullColumn_comp t E u))
  exact ⟨mem,link ▸ V.supported_difference_bound hR ht (E.compLp u) du weak off,law⟩

end ConormalGenerator
end ThermalCrystals.Ground.ColumnEngine
