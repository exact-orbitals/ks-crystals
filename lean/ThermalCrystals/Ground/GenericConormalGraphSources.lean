import ThermalCrystals.Ground.GenericConormalTestAction
import ThermalCrystals.Ground.GenericConormalTestedFormWord

/-! # Continuous source actions on the actual chart graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private exists_word_form from ThermalCrystals.Ground.GenericConormalFormWord
open private conormal_word_smooth from ThermalCrystals.Ground.GenericConormalSourceKernels
open private conormalScalarWord_zero from ThermalCrystals.Ground.GenericConormalTestedFormWord
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "W" => ProductChartGraph 3 Q H
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

private theorem integrated_word_action {U : Set Phys} {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R)
    (F : ConormalChartForm Q U) (w : List ConormalGenerator) (u : Lp Q 2 μ) :
    ∃ (J : Phys → Form) (L : Lp Q 2 μ →L⋆[ℂ] ℂ), (∀ x∈U, ∀ a b, J x a b=conormalScalarWord w (fun y => F.val y a b) x) ∧
      ∀ v : Lp Q 2 μ, (∀ᵐ x ∂μ, x∉U → v x=0) → L v=∫ x : Phys, J x (v x) (u x) := by
  obtain ⟨C,hC,b⟩ := F.bound w.length
  obtain ⟨J,row⟩ := exists_word_form w R ho ball F.val hC (fun f h => (F.smooth f h).of_le (by simp)) b
  obtain ⟨D,hD,order⟩ := conormalScalarWord_jets w 0 R
  have cap (x : Phys) (hx : x∈U) (f h : Q) : ‖J x f h‖≤(D*C)*‖f‖*‖h‖ := by
    have r := order ho ball (fun y => F.val y f h) (mul_nonneg (mul_nonneg hC (norm_nonneg f)) (norm_nonneg h))
      ((F.smooth f h).of_le (by simp)) (fun j hj y hy => b j (by simpa using hj) y hy f h)
    rw [row x hx]
    simpa only [norm_iteratedFDeriv_zero,mul_assoc] using r.2 0 le_rfl x hx
  obtain ⟨L,val⟩ := exists_angular_chart_action J ho.measurableSet
    (fun a b => ((conormal_word_smooth ho w (F.smooth a b)).congr (fun x hx => row x hx a b)).continuousOn) (mul_nonneg hD hC) cap u
  exact ⟨J,L,row,val⟩

namespace ConormalChartColumns
variable {E : Q →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) {U : Set Phys} (F : ConormalChartForm Q U) (Z : ℝ)

/-- The actual (complex) energy action of one signed shorter-word source at an
arbitrary graph test. It uses the true first x-gradient on a kinetic term. -/
def graphTerm (s : ConormalWordSource) (p : W) : ℂ :=
  let u := C.column s.column
  let pole := (Z:ℂ)*(∫ x : Phys, ‖x‖⁻¹ • inner ℂ (E.compLp p.1 x) (E.compLp u x))
  s.factor • match s.kind with
  | .tag => (2:ℂ)⁻¹*(∑ j, inner ℂ (p.2 j) (C.dx s.column j))-pole
  | .pole => pole
  | .coefficient w => ∫ x : Phys, conormalScalarWord w (fun y => F.val y (p.1 x) (u x)) x

/-- The original short source admits a continuous anti-linear extension to the
energy graph, with its physical value at every chart-supported test. -/
theorem exists_graph_term {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R) (s : ConormalWordSource) (hs : s.column.length<N) :
    ∃ L : W →L⋆[ℂ] ℂ, (∀ p : W, (∀ᵐ x ∂μ, x∉U → p.1 x=0) → L p=C.graphTerm F Z s p) ∧
      ∀ (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ a : Q,
        L (realChartTensor E hφ hc a)=C.term F Z s φ a := by
  rcases s with ⟨c,kind,col⟩
  let u := C.column col
  let du := C.dx col
  have weak := C.weak col hs
  have native : HasHilbertWeakGradient (E.compLp u) (fun j => du j) :=
    chartWeakGradient_congr_ae weak (Filter.EventuallyEq.symm (E.coeFn_compLp u)) (fun _ => .rfl)
  obtain ⟨p,_,vp⟩ := angular_original_pole_vector (E.compLp u) du native
  let first : W →L[ℂ] Lp Q 2 μ := ContinuousLinearMap.fst ℂ _ _
  let second : W →L[ℂ] (Fin 3 → Lp H 2 μ) := ContinuousLinearMap.snd ℂ _ _
  let pole : W →L⋆[ℂ] ℂ := (Z:ℂ) • ((innerSLFlip ℂ p).comp ((E.compLpL 2 μ).comp first))
  let kin : W →L⋆[ℂ] ℂ := (2:ℂ)⁻¹ • ∑ j : Fin 3, (innerSLFlip ℂ (du j)).comp ((ContinuousLinearMap.proj j).comp second)
  have pval (w : W) : pole w=(Z:ℂ)*(∫ x : Phys, ‖x‖⁻¹ • inner ℂ (E.compLp w.1 x) (E.compLp u x)) :=
    congrArg ((Z:ℂ)*·) (vp (E.compLp w.1))
  have kval (w : W) : kin w=(2:ℂ)⁻¹*(∑ j, inner ℂ (w.2 j) (du j)) := by
    simp only [kin,smul_apply,sum_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,innerSLFlip_apply_apply];rfl
  cases kind with
  | tag =>
    refine ⟨(c:ℂ) • (kin-pole),fun w _ => ?_,fun φ hφ hc _ a => ?_⟩
    · simp only [graphTerm,smul_apply,sub_apply,kval,pval,Complex.coe_smul];rfl
    · have eq := (conormalTagPair_realChart E Z u du weak hφ hc a).1
      exact (congrArg (c • ·) ((congrArg₂ (·-·) (kval _) (pval _)).trans eq.symm))
  | pole =>
    refine ⟨(c:ℂ) • pole,fun w _ => ?_,fun φ hφ hc _ a => ?_⟩
    · simp only [graphTerm,smul_apply,pval,Complex.coe_smul];rfl
    · have eq := (conormalTagPair_realChart E Z u du weak hφ hc a).2
      exact congrArg (c • ·) ((pval _).trans eq.symm)
  | coefficient word =>
    obtain ⟨J,L,row,action⟩ := integrated_word_action ho ball F word u
    refine ⟨(c:ℂ) • L.comp first,fun w off => ?_,fun φ hφ hc inside a => ?_⟩
    · change (c:ℂ) • L w.1=(c:ℝ) • _
      rw [Complex.coe_smul,action _ off]
      apply congrArg (c • ·) (integral_congr_ae _)
      filter_upwards [off] with x hx
      by_cases mem : x∈U
      · exact row x mem _ _
      · simp [hx mem,conormalScalarWord_zero]
    · let w := realChartTensor E hφ hc a
      obtain ⟨val,_⟩ := realChartTensor_spec E hφ hc a
      have off : ∀ᵐ x ∂μ, x∉U → w.1 x=0 := val.mono fun x h hx => by
        simp [show w.1 x=_ from h,image_eq_zero_of_notMem_tsupport (fun i => hx (inside i))]
      change (c:ℂ) • L w.1=(c:ℝ) • _
      rw [Complex.coe_smul,action _ off]
      apply congrArg (c • ·) (integral_congr_ae _)
      filter_upwards [val] with x hx
      rw [show w.1 x=φ x • a from hx]
      have realLeft (A : Form) (b d : Q) (t : ℝ) : A (t • b) d=t • A b d := by simp [←Complex.coe_smul]
      rw [realLeft]
      by_cases mem : x∈U
      · rw [row x mem]
      · simp [image_eq_zero_of_notMem_tsupport (fun i => mem (inside i))]

private theorem exists_graph_sum {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R)
    (terms : List ConormalWordSource) (short : ∀ s∈terms, s.column.length<N) :
    ∃ L : W →L⋆[ℂ] ℂ, (∀ p : W, (∀ᵐ x ∂μ, x∉U → p.1 x=0) →
      L p=(terms.map (fun s => C.graphTerm F Z s p)).sum) ∧
      ∀ (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ a : Q,
        L (realChartTensor E hφ hc a)=(terms.map (fun s => C.term F Z s φ a)).sum := by
  induction terms with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons h t ih =>
    obtain ⟨a,ag,atens⟩ := C.exists_graph_term F Z ho ball h (short h (List.mem_cons_self ..))
    obtain ⟨b,bg,btens⟩ := ih (fun s hs => short s (List.mem_cons_of_mem _ hs))
    refine ⟨a+b,fun p hp => ?_,fun φ hφ hc hu v => ?_⟩
    · simp only [add_apply,ag p hp,bg p hp,List.map_cons,List.sum_cons]
    · simp only [add_apply,atens φ hφ hc hu v,btens φ hφ hc hu v,List.map_cons,List.sum_cons]

/-- Every commutator in the ordered word gives a single continuous source on the
native energy graph. Its value on every supported graph is the explicit finite
sum of the actual lower-order first-gradient, pole, and scalar-form actions. -/
theorem exists_word_graph_source {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R)
    (word : List ConormalGenerator) (legal : word.length≤N) :
    ∃ L : W →L⋆[ℂ] ℂ, (∀ p : W, (∀ᵐ x ∂μ, x∉U → p.1 x=0) →
      L p=((conormalWordSources word).map (fun s => C.graphTerm F Z s p)).sum) ∧
      ∀ (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ a : Q,
        L (realChartTensor E hφ hc a)=((conormalWordSources word).map (fun s => C.term F Z s φ a)).sum :=
  C.exists_graph_sum F Z ho ball _ (fun s hs => (conormalWordSources_shorter word s hs).trans_le legal)

end ConormalChartColumns
end ThermalCrystals.Ground.ColumnEngine
