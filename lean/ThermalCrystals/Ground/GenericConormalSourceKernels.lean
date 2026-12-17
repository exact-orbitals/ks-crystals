import ThermalCrystals.Ground.GenericConormalFormWord
import ThermalCrystals.Ground.GenericConormalOperatorTransport

/-! # Physical transport identities for each source kernel in the conormal equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private exists_word_form from ThermalCrystals.Ground.GenericConormalFormWord
open private weakGradient_comp from ThermalCrystals.Ground.GenericConormalTagFormEquation
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- Fixed-system primitive regularity of the complete x-chart form. Each finite
jet has a bound; the constants here can depend on the finite system. -/
structure ConormalChartForm (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℂ Q] (U : Set Phys) where
  val : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ
  smooth : ∀ f h, ContDiffOn ℝ ∞ (fun x => val x f h) U
  bound : ∀ m : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ j ≤ m, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => val y f h) x‖≤C*‖f‖*‖h‖

/-- The coefficient derivative is taken with the two vectors fixed at their values
for the integration point, as required by the original weak Leibniz formula. -/
def conormalWordFormPair {U : Set Phys} (F : ConormalChartForm Q U) (word : List ConormalGenerator)
    (φ : Phys → ℝ) (a : Q) (u : Phys → Q) :=
  ∫ x : Phys, φ x • conormalScalarWord word (fun y => F.val y a (u x)) x

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] in
private theorem conormal_word_smooth {U : Set Phys} (ho : IsOpen U) (w : List ConormalGenerator) {f : Phys → ℂ}
    (hs : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (conormalScalarWord w f) U := by
  induction w with
  | nil => exact hs
  | cons v w prev => exact (prev.fderiv_of_isOpen ho (m:=∞) (by simp)).clm_apply v.generatorMap.contDiff.contDiffOn

/-- Differentiating any previously produced physical form kernel on a compact test
adds its new outer coefficient derivative and the weak derivative of the column. -/
theorem ConormalGenerator.transport_word_form {U : Set Phys} (V : ConormalGenerator) (word : List ConormalGenerator)
    {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R) (F : ConormalChartForm Q U) {u v : Phys → Q}
    (hu : LocallyIntegrable u μ) (hv : LocallyIntegrable v μ) (rep : V.WeakDerivativeOn U u v)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆U) (a : Q) :
    -conormalWordFormPair F word (V.adjointTest φ) a u = conormalWordFormPair F word φ a v + conormalWordFormPair F (V::word) φ a u := by
  obtain ⟨C,hC,bound⟩ := F.bound (1+word.length)
  obtain ⟨J,row⟩ := exists_word_form word R ho ball F.val hC (fun f h => (F.smooth f h).of_le (by simp))
    (fun j hj => bound j (by omega))
  obtain ⟨D,hD,uniform⟩ := conormalScalarWord_jets word 1 R
  have cap (x : Phys) (hx : x∈U) (f h : Q) := uniform ho ball (fun y => F.val y f h)
    (mul_nonneg (mul_nonneg hC (norm_nonneg f)) (norm_nonneg h)) ((F.smooth f h).of_le (by simp))
    (fun j hj y hy => bound j hj y hy f h)
  have loc (x : Phys) (hx : x∈U) (f h : Q) : (fun y => J y f h)=ᶠ[𝓝 x] conormalScalarWord word (fun y => F.val y f h) :=
    Filter.mem_of_superset (ho.mem_nhds hx) fun y hy => row y hy f h
  have normJ (x : Phys) (hx : x∈U) : ‖J x‖≤D*C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD hC)
    intro f
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    rw [row x hx]
    simpa only [norm_iteratedFDeriv_zero,mul_assoc] using (cap x hx f h).2 0 (by norm_num) x hx
  have dJ (x : Phys) (hx : x∈U) (f h : Q) : ‖fderiv ℝ (fun y => J y f h) x‖≤D*C*‖f‖*‖h‖ := by
    rw [(loc x hx f h).fderiv_eq]
    simpa only [norm_iteratedFDeriv_one,mul_assoc] using (cap x hx f h).2 1 le_rfl x hx
  have smooth (f h : Q) := (conormal_word_smooth ho word (F.smooth f h)).congr (fun x hx => row x hx f h)
  obtain ⟨G,jet,prod⟩ := V.form_product_source J ho smooth (mul_nonneg hD hC) normJ dJ
  have read {W : List ConormalGenerator} (B : Phys → Form) (r : ∀ x∈U, ∀ f h, B x f h=conormalScalarWord W (fun y => F.val y f h) x)
      (ψ : Phys → ℝ) (supp : tsupport ψ⊆U) (z : Phys → Q) : (∫ x : Phys, ψ x • B x a (z x)) = conormalWordFormPair F W ψ a z := by
    apply integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x∈U
    · rw [r x hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun i => hx (supp i))]
  have h := prod rep hu hv φ hs hc inside a
  rw [read J row _ ((V.adjointTest_support φ).trans inside),read J row _ inside,
    read (W:=V::word) G (fun x hx f h => ((jet x hx).2 f h).trans (congrArg (fun L : Phys →L[ℝ] ℂ => L (V.generatorMap x)) (loc x hx f h).fderiv_eq)) _ inside] at h
  rw [h];abel

end ThermalCrystals.Ground.ColumnEngine
