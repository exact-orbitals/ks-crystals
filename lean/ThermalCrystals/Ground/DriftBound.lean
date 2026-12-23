module

public import ThermalCrystals.Ground.AngularDrift
public import ThermalCrystals.Ground.TailSobolev

/-!
# The operator `∂_r - d/r` on functions of degree `d`

Suppose that `h` has degree `d` in the angles of the first variable and `a + 1` derivatives in the
first variable near the axis, `a ≤ d + 2`. Then `∂_r h - (d/r) h` has `a` derivatives there
(`exists_drift_bound`), although `h/r` alone may not. The reason is that it is a combination of
the functions `(x_i/r) T_{d+1}(∂_i h)`, where `T_{d+1}` keeps the degrees at least `d + 1`, and
these functions vanish to the order `a` on the axis.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The operator `∂_r - d/r` in the first variable, for the gradient `g` of `h`. -/
def radialDrift (d : ℕ) (g : Fin 3 → Euclid 6 → H) (h : Euclid 6 → H) (z : Euclid 6) : H :=
  (∑ i, (tagX z i / ‖tagX z‖) • g i z) - ((d : ℝ) / ‖tagX z‖) • h z

/-- The gradient in the first variable has one derivative less. -/
theorem JetBound.gradient {U : Set (Euclid 6)} {p s : ℕ} {B : ℝ} {f : Euclid 6 → H}
    (h : JetBound U (tagOrder (p + 1) s) B f) (i : Fin 3) :
    ∃ g, HasWeakDerivative U {letterX i} f g ∧ JetBound U (tagOrder p s) B g := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  have up {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p s) : letterX i ::ₘ c ∈ tagOrder (p + 1) s :=
    ⟨by rw [orderX_cons_letterX]; exact Nat.succ_le_succ hc.1,
      by rw [orderY_cons_letterX]; exact hc.2⟩
  refine ⟨J (letterX i ::ₘ 0), jet.weak _ (up (zero_mem_tagOrder p s)),
    fun c => J (letterX i ::ₘ c), ?_, rfl, fun c hc => bound _ (up hc)⟩
  exact (jet.shift (letterX i)).mono subset_rfl (isLowerSet_tagOrder p s) fun c hc => up hc

section Identity

variable {ρ₀ ρ₁ σ₀ σ₁ B B' : ℝ} {d : ℕ} {h : Euclid 6 → H} {g : Fin 3 → Euclid 6 → H}

/-- On a smaller ball `∂_r h - (d/r) h` is a combination of the functions
`(x_i/r) T_{d+1}(∂_i h)`. -/
theorem radialDrift_eq (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁)
    (hh : SquareBound (tagBall ρ₁ σ₁) B h) (hg : ∀ i, SquareBound (tagBall ρ₁ σ₁) B' (g i))
    (weak : ∀ i, HasWeakDerivative (tagBall ρ₁ σ₁) {letterX i} h (g i))
    (low : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ →
      regionTail (tagBall ρ₁ σ₁) d h z = h z)
    (high : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ →
      regionTail (tagBall ρ₁ σ₁) (d + 1) h z = 0) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₀ σ₀ →
      radialDrift d g h z = ((2 * (d : ℝ) + 1) / (d + 1)) •
        ∑ i, (tagX z i / ‖tagX z‖) • regionTail (tagBall ρ₁ σ₁) (d + 1) (g i) z := by
  obtain ⟨χ, η, θ, hη, hθ, hθ₁, product, one, supp⟩ := exists_product_cutoff hρ₀ hσ₀ hρ hσ
  have openU := isOpen_tagBall ρ₁ σ₁
  have mU := openU.measurableSet
  have sub : tagBall ρ₀ σ₀ ⊆ tagBall ρ₁ σ₁ := tagBall_mono hρ.le hσ.le
  have lh := hh.locallyL2 mU
  have lg (i) := (hg i).locallyL2 mU
  -- a tail of the localized function
  have cut (e : ℕ) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), twoTagTail e (cutFunction χ h) z =
      χ z • regionTail (tagBall ρ₁ σ₁) e h z := by
    filter_upwards [twoTagTail_product (d := e) hη hθ hθ₁ (u := columnOn (tagBall ρ₁ σ₁) h)
      (v := cutFunction χ h) (by
        filter_upwards [cutFunction_ae lh supp, columnOn_ae hh mU] with z h₁ h₂
        rw [h₁, h₂, ← product]
        by_cases hz : z ∈ tagBall ρ₁ σ₁
        · rw [indicator_of_mem hz]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hz (supp h), zero_smul, zero_smul])]
      with z hz
    rw [hz, ← product]
    rfl
  have off {z : Euclid 6} (hz : z ∉ tagBall ρ₁ σ₁) : χ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (supp h)
  have low' : twoTagTail d (cutFunction χ h) = cutFunction χ h := by
    refine Lp.ext ?_
    filter_upwards [cut d, cutFunction_ae lh supp, low] with z h₁ h₂ h₃
    rw [h₁, h₂]
    by_cases hz : z ∈ tagBall ρ₁ σ₁
    · rw [h₃ hz]
    · rw [off hz, zero_smul, zero_smul]
  have high' : twoTagTail (d + 1) (cutFunction χ h) = 0 := by
    refine Lp.ext ?_
    filter_upwards [cut (d + 1), high, Lp.coeFn_zero H 2 (volume : Measure (Euclid 6))]
      with z h₁ h₂ h₃
    rw [h₁, h₃]
    by_cases hz : z ∈ tagBall ρ₁ σ₁
    · rw [h₂ hz, smul_zero, Pi.zero_apply]
    · rw [off hz, zero_smul, Pi.zero_apply]
  have key := twoTagTail_drift d (fun i => (weak i).cut lh (lg i) supp) low' high'
  have value (i : Fin 3) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₀ σ₀ →
      cutFunction χ h z = h z ∧
        (cutFunction (cutDeriv (letterX i) χ) h + cutFunction χ (g i) : Column 6 H) z = g i z := by
    filter_upwards [cutFunction_ae lh supp, cutFunction_ae (lg i) supp,
      cutFunction_ae lh ((tsupport_cutDeriv (letterX i) χ).trans supp),
      Lp.coeFn_add (cutFunction (cutDeriv (letterX i) χ) h) (cutFunction χ (g i))]
      with z h₁ h₂ h₃ h₄ hz
    have flat : cutDeriv (letterX i) χ z = 0 := by
      have : ⇑χ =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
        filter_upwards [(isOpen_tagBall ρ₀ σ₀).mem_nhds hz] with w hw using one w hw
      rw [cutDeriv_apply, this.fderiv_eq, fderiv_fun_const]
      rfl
    rw [h₄, Pi.add_apply, h₁, h₂, h₃, one z hz, flat, zero_smul, one_smul, one_smul, zero_add]
    exact ⟨rfl, rfl⟩
  have same (i : Fin 3) := twoTagTail_local (d := d + 1) (tagProduct_tagBall ρ₀ σ₀)
    (u := cutFunction (cutDeriv (letterX i) χ) h + cutFunction χ (g i))
    (v := columnOn (tagBall ρ₁ σ₁) (g i)) (by
      filter_upwards [value i, columnOn_eq (hg i) mU] with z h₁ h₂ hz
      rw [(h₁ hz).2, h₂ (sub hz)])
  filter_upwards [key, ae_all_iff.mpr value, ae_all_iff.mpr same] with z h₁ h₂ h₃ hz
  have e₁ (i) := (h₂ i hz).2
  have e₂ (i) := h₃ i hz
  simp only [(h₂ 0 hz).1, e₁, e₂] at h₁
  change _ = ((2 * (d : ℝ) + 1) / (d + 1)) • ∑ i, (tagX z i / ‖tagX z‖) •
    twoTagTail (d + 1) (columnOn (tagBall ρ₁ σ₁) (g i)) z
  rw [h₁, smul_smul, show (2 * (d : ℝ) + 1) / (d + 1) * ((d + 1) / (2 * d + 1)) = 1 by field_simp,
    one_smul]
  rfl

end Identity

/-- Keeping the degrees at least `d` twice is the same as keeping them once. -/
theorem regionTail_idem {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (d : ℕ) (f : Euclid 6 → H) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₀ σ₀ →
      regionTail (tagBall ρ₀ σ₀) d (regionTail (tagBall ρ₁ σ₁) d f) z =
        regionTail (tagBall ρ₁ σ₁) d f z := by
  have := twoTagTail_local (d := d) (tagProduct_tagBall ρ₀ σ₀)
    (columnOn_eq (Lp.squareBound (U := tagBall ρ₀ σ₀)
      (twoTagTail d (columnOn (tagBall ρ₁ σ₁) f))) (isOpen_tagBall ρ₀ σ₀).measurableSet)
  filter_upwards [this] with z hz mem
  refine (hz mem).trans ?_
  rw [twoTagTail_idem]
  rfl

/-- The coordinates of the unit vector. -/
theorem contDiffOn_direction (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Phys => x i / ‖x‖) {0}ᶜ := by
  refine ((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).contDiff.contDiffOn).div ?_ fun x hx =>
    norm_ne_zero_iff.mpr hx
  exact contDiffOn_id.norm ℝ fun x hx => hx

/-- **The operator `∂_r - d/r` on functions of degree `d`** costs one derivative. -/
theorem exists_drift_bound.{u} (d s : ℕ) {a : ℕ} (ha : a ≤ d + 2) {ρ₀ ρ₁ σ₀ σ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁) (hρ₁ : ρ₁ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {B : ℝ} {h : Euclid 6 → H} {g : Fin 3 → Euclid 6 → H},
      JetBound (tagBall ρ₁ σ₁) (tagOrder (a + 1) s) B h →
      (∀ i, LocallyL2 (tagBall ρ₁ σ₁) (g i)) →
      (∀ i, HasWeakDerivative (tagBall ρ₁ σ₁) {letterX i} h (g i)) →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ →
        regionTail (tagBall ρ₁ σ₁) d h z = h z) →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ →
        regionTail (tagBall ρ₁ σ₁) (d + 1) h z = 0) →
      JetBound (tagBall ρ₀ σ₀) (tagOrder a s) (C * B) (radialDrift d g h) := by
  obtain ⟨ρ, hρ', hρ''⟩ := exists_between hρ
  obtain ⟨σ, hσ', hσ''⟩ := exists_between hσ
  obtain ⟨C₁, hC₁, tail⟩ := exists_regionTail_bound.{u} (d + 1) a s (hρ₀.trans hρ')
    (hσ₀.trans hσ') hρ'' hσ''
  obtain ⟨C₂, hC₂, order⟩ := exists_tail_order.{u} (d + 1) a s hρ₀ hσ₀ hρ' hσ' (hρ''.le.trans hρ₁)
  choose D hD direction using fun i => exists_homogeneous_bound.{u} (contDiffOn_direction i)
    (a := 0)
    (fun t ht x _ => by
      rw [zpow_zero, one_mul, norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul,
        mul_div_mul_left _ _ ht.ne']) a s
  refine ⟨(2 * (d : ℝ) + 1) / (d + 1) * ((D 0 + D 1 + D 2) * (C₂ * C₁)), by
    have := hD 0; have := hD 1; have := hD 2; positivity, ?_⟩
  intro H _ _ _ _ B h g jet loc weak low high
  have openU := isOpen_tagBall ρ₁ σ₁
  have openV := isOpen_tagBall ρ₀ σ₀
  have zero := zero_mem_tagOrder a s
  -- the gradient
  have grad (i : Fin 3) : JetBound (tagBall ρ₁ σ₁) (tagOrder a s) B (g i) := by
    obtain ⟨g', weak', jet'⟩ := jet.gradient i
    exact jet'.congr zero openU ((weak i).unique openU (loc i) (jet'.locallyL2 zero) weak')
  have square (i) : SquareBound (tagBall ρ₁ σ₁) B (g i) := by
    obtain ⟨J, -, start, bound⟩ := grad i
    exact start ▸ bound 0 zero
  have squareh : SquareBound (tagBall ρ₁ σ₁) B h := by
    obtain ⟨J, -, start, bound⟩ := jet
    exact start ▸ bound 0 (zero_mem_tagOrder _ _)
  -- each term vanishes to the order `a`
  have term (i : Fin 3) : JetBound (tagBall ρ₀ σ₀) (tagOrder a s) (D i * (C₂ * (C₁ * B))) fun z =>
      (tagX z i / ‖tagX z‖) • regionTail (tagBall ρ₁ σ₁) (d + 1) (g i) z := by
    have fixed := regionTail_idem (ρ₀ := ρ) (σ₀ := σ) (ρ₁ := ρ₁) (σ₁ := σ₁) (d + 1) (g i)
    obtain ⟨J, jetJ, start, bound⟩ := tail (grad i)
    rw [← start] at fixed ⊢
    have := direction i (order jetJ bound fixed)
    exact this.jetBound (hρ.le.trans hρ₁) le_rfl (by omega)
  have sum := (((term 0).add (term 1)).add (term 2)).fibre
    (((2 * (d : ℝ) + 1) / (d + 1)) • ContinuousLinearMap.id ℝ H) (c := (2 * (d : ℝ) + 1) / (d + 1))
    (by positivity) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)
  refine (sum.congr zero openV ?_).mono subset_rfl (isLowerSet_tagOrder a s) subset_rfl
    (le_of_eq (by ring))
  filter_upwards [radialDrift_eq hρ₀ hσ₀ hρ hσ squareh square weak low high] with z hz mem
  rw [hz mem, Fin.sum_univ_three]
  rfl

end ThermalCrystals.Ground.LiftRegularity
