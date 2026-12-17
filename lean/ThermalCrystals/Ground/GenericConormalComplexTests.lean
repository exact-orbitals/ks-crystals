import ThermalCrystals.Ground.GenericConormalTestAction

/-! # Passing real compact tensor probes to the complete complex energy core -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
variable {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "μ" => (volume : Measure Phys)

private theorem complex_smul_parts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (c : ℂ) (v : X) :
    c • v=c.re • v + Complex.I • (c.im • v) := by
  rw [←Complex.coe_smul,←Complex.coe_smul,smul_smul,←add_smul]
  exact congrArg (· • v) (by simpa [mul_comm] using c.re_add_im.symm)

/-- Both the value and each physical Cartesian derivative split in the complex
chart graph. The imaginary part has the same real Fourier and cutoff convention. -/
theorem productChartTensor_split_real (E : Q →L[ℂ] H) {φ : Phys → ℂ} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (a : Q) :
    productChartTensor E hs hc a=realChartTensor E (Complex.reCLM.contDiff.comp hs) (hc.comp_left rfl) a +
      Complex.I • realChartTensor E (Complex.imCLM.contDiff.comp hs) (hc.comp_left rfl) a := by
  let dr := Complex.reCLM.contDiff (n:=∞) |>.comp hs
  let di := Complex.imCLM.contDiff (n:=∞) |>.comp hs
  let pr := realChartTensor E dr (hc.comp_left rfl) a
  let pi := realChartTensor E di (hc.comp_left rfl) a
  obtain ⟨entry,grad⟩ := productChartTensor_spec E hs hc a
  obtain ⟨re,rg⟩ := realChartTensor_spec E dr (hc.comp_left rfl) a
  obtain ⟨ie,ig⟩ := realChartTensor_spec E di (hc.comp_left rfl) a
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [entry,re,ie,Lp.coeFn_add pr.1 (Complex.I • pi.1),Lp.coeFn_smul Complex.I pi.1] with x h hr hi ha hm
    change (productChartTensor E hs hc a).1 x = (pr.1+Complex.I • pi.1 : Lp Q 2 μ) x
    rw [h,ha];dsimp only [Pi.add_apply];rw [hm];dsimp only [Pi.smul_apply];rw [show pr.1 x=_ from hr,show pi.1 x=_ from hi]
    exact complex_smul_parts _ _
  · funext j
    apply Lp.ext
    filter_upwards [grad j,rg j,ig j,Lp.coeFn_add (pr.2 j) (Complex.I • pi.2 j),Lp.coeFn_smul Complex.I (pi.2 j)] with x h hr hi ha hm
    change (productChartTensor E hs hc a).2 j x = (pr.2 j+Complex.I • pi.2 j : Lp H 2 μ) x
    rw [h,ha];dsimp only [Pi.add_apply];rw [hm];dsimp only [Pi.smul_apply];rw [show pr.2 j x=_ from hr,show pi.2 j x=_ from hi]
    rw [fderiv_comp x Complex.reCLM.differentiableAt (hs.differentiable (by simp) x),Complex.reCLM.fderiv,
      fderiv_comp x Complex.imCLM.differentiableAt (hs.differentiable (by simp) x),Complex.imCLM.fderiv]
    exact complex_smul_parts _ _

/-- Equality on real scalar probes times arbitrary complex spectator vectors is
enough for the full complex scalar test class required by the physical estimate. -/
theorem complex_product_action_of_real (E : Q →L[ℂ] H) {U : Set Phys} {domain : Q → Prop}
    (L R : ProductChartGraph 3 Q H →L⋆[ℂ] ℂ)
    (eq : ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ a, domain a →
      L (realChartTensor E hs hc a)=R (realChartTensor E hs hc a)) :
    ∀ (φ : Phys → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ a, domain a →
      L (productChartTensor E hs hc a)=R (productChartTensor E hs hc a) := by
  intro φ hs hc supp a ha
  rw [productChartTensor_split_real E hs hc a,map_add,map_add,map_smulₛₗ,map_smulₛₗ]
  have support (T : ℂ →L[ℝ] ℝ) : tsupport (T ∘ φ) ⊆ U := by
    apply Subset.trans _ supp
    apply closure_mono
    intro x hx zero
    apply hx
    simp [Function.comp_apply,zero]
  rw [eq _ _ _ (support Complex.reCLM) a ha,eq _ _ _ (support Complex.imCLM) a ha]

end ThermalCrystals.Ground.ColumnEngine
