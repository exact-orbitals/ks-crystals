module

public import ThermalCrystals.Ground.ConormalFormSource

/-! # The spectator source from the primitive scalar form derivatives -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- The real scalar component of a bounded sesquilinear form with the first vector fixed. -/
private def realChartRow (L : ℂ →L[ℝ] ℝ) (F : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (a : Q) : Q →L[ℝ] ℝ :=
  L.comp ((F a).restrictScalars ℝ)

private theorem realChartRow_norm (L : ℂ →L[ℝ] ℝ) (F : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (a : Q) :
    ‖realChartRow L F a‖ ≤ ‖L‖*(‖F‖*‖a‖) :=
  L.opNorm_comp_le _ |>.trans <| mul_le_mul_of_nonneg_left
    (by simpa using F.le_opNorm a) (norm_nonneg L)

/-- The form row at a tagged position weighted by a scalar test. -/
private def tagRow (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) (a : Q) (φ : Phys → ℝ) (x : Phys) : Q →L[ℂ] ℂ :=
  φ x • F x a

private theorem row_integrable {u : Phys → Q} (hu : LocallyIntegrable u (volume : Measure Phys))
    [TopologicalSpace.SeparableSpace Q] (A : Phys → Q →L[ℂ] ℂ)
    (hs : ∀ q, Continuous (fun x => A x q)) {K : Set Phys} (hK : IsCompact K)
    (C : ℝ) (hb : ∀ x, ‖A x‖ ≤ K.indicator (fun _ => C) x) :
    Integrable (fun x => A x (u x)) (volume : Measure Phys) := by
  let := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have hm := measurable_uncurry_of_continuous_of_measurable (u := fun q x => A x q)
    (fun x => (A x).continuous) (fun q => (hs q).measurable)
  have me := hm.comp_aemeasurable (hu.aestronglyMeasurable.aemeasurable.prodMk aemeasurable_id)
  have hi : Integrable (K.indicator (fun x => C*‖u x‖)) (volume : Measure Phys) :=
    (integrable_indicator_iff hK.measurableSet).2 ((hu.integrableOn_isCompact hK).norm.const_mul C)
  apply hi.mono' me.aestronglyMeasurable
  filter_upwards with x
  apply ((A x).le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans_eq
  by_cases hx : x ∈ K <;> simp [hx]

private theorem complex_cutoff_row_smooth {U : Set Phys} (ho : IsOpen U) {φ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hU : tsupport φ ⊆ U) (f : Phys → ℂ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x => φ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.smul ((hf x hx).contDiffAt (ho.mem_nhds hx))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun e => hx (hU e))] with y hy
    simp [hy]

private theorem conormal_product_real [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    {V : ConormalGenerator} {U : Set Phys} (ho : IsOpen U) {u v : Phys → Q}
    (d : V.WeakDerivativeOn U u v) (hu : LocallyIntegrable u (volume : Measure Phys))
    (hv : LocallyIntegrable v (volume : Measure Phys)) (F G : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (hs : ∀ a b, ContDiffOn ℝ ∞ (fun x => F x a b) U)
    (hG : ∀ x ∈ U, ∀ a b, G x a b = fderiv ℝ (fun y => F y a b) x (V.generatorMap x))
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ U)
    {C D : ℝ} (cap : ∀ x ∈ tsupport φ, ‖F x‖ ≤ C ∧ ‖G x‖ ≤ D)
    (L : ℂ →L[ℝ] ℝ) (a : Q) :
    (∫ x : Phys, L (V.adjointTest φ x • F x a (u x) + φ x • G x a (u x))) =
      -(∫ x : Phys, L (φ x • F x a (v x))) := by
  let A := fun x => realChartRow L (F x) a
  let B := fun x => realChartRow L (G x) a
  simp only [map_add,map_smul,smul_eq_mul]
  apply d.multiplier_row ho hu hv A B
    (fun q => L.contDiff.comp_contDiffOn (hs a q)) _ φ hφ hc hU
    (C := ‖L‖*(C*‖a‖)) (D := ‖L‖*(D*‖a‖))
  · intro x hx
    exact ⟨(realChartRow_norm L _ _).trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (cap x hx).1 (norm_nonneg _)) (norm_nonneg _),
      (realChartRow_norm L _ _).trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (cap x hx).2 (norm_nonneg _)) (norm_nonneg _)⟩
  · intro x hx q
    have he := ((hs a q x hx).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    change L (G x a q) = fderiv ℝ (L ∘ (fun y => F y a q)) x _
    rw [hG x hx,fderiv_comp x L.differentiableAt he,L.fderiv]
    rfl

theorem tagRow_integrable [TopologicalSpace.SeparableSpace Q]
    {U : Set Phys} (ho : IsOpen U) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (hs : ∀ a b, ContDiffOn ℝ ∞ (fun x => F x a b) U) {C : ℝ}
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hU : tsupport φ ⊆ U) (cap : ∀ x ∈ tsupport φ, ‖F x‖ ≤ C) (a : Q)
    {u : Phys → Q} (hu : LocallyIntegrable u (volume : Measure Phys)) :
    Integrable (fun x => φ x • F x a (u x)) (volume : Measure Phys) := by
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuous hφ.continuous
  apply row_integrable hu (tagRow F a φ)
    (fun q => (complex_cutoff_row_smooth ho hφ hU _ (hs a q)).continuous) hc (D*(C*‖a‖))
  intro x
  by_cases hx : x ∈ tsupport φ
  · simp only [tagRow,norm_smul,indicator_of_mem hx]
    exact mul_le_mul (hD x) (((F x).le_opNorm a).trans <| mul_le_mul_of_nonneg_right
      (cap x hx) (norm_nonneg _)) (norm_nonneg _) ((norm_nonneg _).trans (hD x))
  · simp only [tagRow,norm_smul,indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx,norm_zero,zero_mul,le_refl]

/-- The product rule for the multiplication term. It constructs the bounded spectator form G = V F
from the original scalar derivatives and computes the weak source on every compact chart test and
every fixed spectator a. -/
theorem ConormalGenerator.form_product_source [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    (V : ConormalGenerator) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) {U : Set Phys} (ho : IsOpen U)
    (hs : ∀ a b, ContDiffOn ℝ ∞ (fun x => F x a b) U) {C D : ℝ} (hD : 0 ≤ D)
    (hF : ∀ x ∈ U, ‖F x‖ ≤ C)
    (hd : ∀ x ∈ U, ∀ a b, ‖fderiv ℝ (fun y => F y a b) x‖ ≤ D*‖a‖*‖b‖) :
    ∃ G : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ,
      (∀ x ∈ U, ‖G x‖ ≤ D*‖V.generatorMap‖*‖x‖ ∧
        ∀ a b, G x a b = fderiv ℝ (fun y => F y a b) x (V.generatorMap x)) ∧
      ∀ {u v : Phys → Q}, V.WeakDerivativeOn U u v →
        LocallyIntegrable u (volume : Measure Phys) → LocallyIntegrable v (volume : Measure Phys) →
        ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ a : Q,
        (∫ x : Phys, V.adjointTest φ x • F x a (u x)) =
          -(∫ x : Phys, φ x • F x a (v x)) - ∫ x : Phys, φ x • G x a (u x) := by
  obtain ⟨G,jets⟩ := V.exists_form_jet F ho (fun a b => (hs a b).of_le (by simp)) hD hd
  refine ⟨G,jets,?_⟩
  intro u v d hu hv φ hφ hc hU a
  have hG := fun x hx => (jets x hx).2
  have sG (c b : Q) : ContDiffOn ℝ ∞ (fun x => G x c b) U := by
    apply (((hs c b).fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply V.generatorMap.contDiff.contDiffOn).congr
    exact fun x hx => hG x hx c b
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  have cap (x : Phys) (hx : x ∈ tsupport φ) : ‖F x‖ ≤ C ∧ ‖G x‖ ≤ D*‖V.generatorMap‖*R :=
    ⟨hF _ (hU hx),((jets _ (hU hx)).1).trans <| mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp (hR hx)) (by positivity)⟩
  have sup := V.adjointTest_support φ
  have chk : HasCompactSupport (V.adjointTest φ) := hc.of_isClosed_subset (isClosed_tsupport _) sup
  have i₁ := tagRow_integrable ho F hs _ (V.adjointTest_smooth hφ) chk (sup.trans hU)
    (fun x hx => (cap x (sup hx)).1) a hu
  have i₂ := tagRow_integrable ho G sG φ hφ hc hU (fun x hx => (cap x hx).2) a hu
  have i₃ := tagRow_integrable ho F hs φ hφ hc hU (fun x hx => (cap x hx).1) a hv
  have h (L : ℂ →L[ℝ] ℝ) := conormal_product_real ho d hu hv F G hs hG φ hφ hc hU cap L a
  have eq (L : ℂ →L[ℝ] ℝ) :
      L (∫ x : Phys, V.adjointTest φ x • F x a (u x)) =
      L (-(∫ x : Phys, φ x • F x a (v x)) - ∫ x : Phys, φ x • G x a (u x)) := by
    have e := h L
    have hi : Integrable (fun x : Phys => V.adjointTest φ x • F x a (u x) + φ x • G x a (u x)) volume := i₁.add i₂
    rw [L.integral_comp_comm hi,L.integral_comp_comm i₃,integral_add i₁ i₂,map_add] at e
    rw [map_sub,map_neg]
    linarith
  exact Complex.ext (eq Complex.reCLM) (eq Complex.imCLM)

end ThermalCrystals.Ground.ColumnRegularity
