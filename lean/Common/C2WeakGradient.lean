import Mathlib

/-!
# Weak gradients of real functions on ℝ³

The predicate is integration by parts against smooth compactly supported
test functions. Its linearity uses
the integrability of the two test pairings; no Bochner junk-value
additivity is used. The uniqueness theorem is the distribution
fundamental lemma in Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff.
Here only a.e. invariance, linearity, and uniqueness (including L²)
are claimed. No Sobolev product/quotient rule or H¹ completeness is assumed.
-/

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace RealAnalysis.C2WeakGradient

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev vol3 : Measure R3 := volume

/-- The weak-gradient predicate, with respect to Lebesgue volume. -/
def HasWeakGradient (f : R3 → ℝ) (g : R3 → R3) : Prop :=
  ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : R3,
    ∫ x, f x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫_ℝ * φ x

private theorem directional_cont {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : R3) :
    Continuous (fun x => fderiv ℝ φ x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (hφ.continuous_fderiv (by simp))

/-- The left test integral is honest Bochner integration for locally
integrable f: the differentiated smooth test is continuous and compactly supported. -/
theorem integrable_test_direction {f φ : R3 → ℝ} (hf : LocallyIntegrable f vol3)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (v : R3) :
    Integrable (fun x => f x * fderiv ℝ φ x v) vol3 := by
  have h := hf.integrable_smul_left_of_hasCompactSupport (directional_cont hφ v)
    (hcs.fderiv_apply ℝ v)
  simpa only [smul_eq_mul, mul_comm] using h

private theorem inner_weight (v w : R3) (c : ℝ) :
    ⟪v, c • w⟫_ℝ = ⟪w, v⟫_ℝ * c := by
  rw [real_inner_smul_right, real_inner_comm w v, mul_comm]

/-- The right test integral is honest Bochner integration for locally integrable g. -/
theorem integrable_gradient_test {g : R3 → R3} {φ : R3 → ℝ}
    (hg : LocallyIntegrable g vol3) (hφ : Continuous φ) (hcs : HasCompactSupport φ) (v : R3) :
    Integrable (fun x => ⟪g x, v⟫_ℝ * φ x) vol3 := by
  have hInt : Integrable (fun x : R3 => φ x • g x) vol3 :=
    hg.integrable_smul_left_of_hasCompactSupport hφ hcs
  let L : R3 →L[ℝ] ℝ := innerSL ℝ v
  have hL : Integrable (L ∘ fun x : R3 => φ x • g x) vol3 :=
    L.integrable_comp hInt
  change Integrable (fun x : R3 => ⟪v, φ x • g x⟫_ℝ) vol3 at hL
  have hEq : (fun x : R3 => ⟪v, φ x • g x⟫_ℝ) =
      (fun x : R3 => ⟪g x, v⟫_ℝ * φ x) := funext (fun x => inner_weight v (g x) (φ x))
  rwa [hEq] at hL

namespace HasWeakGradient

theorem zero : HasWeakGradient (fun _ => 0) (fun _ => 0) := by
  intro φ _ _ v
  simp

theorem congr_ae {f f' : R3 → ℝ} {g g' : R3 → R3}
    (h : HasWeakGradient f g) (hf : f =ᵐ[vol3] f') (hg : g =ᵐ[vol3] g') :
    HasWeakGradient f' g' := by
  intro φ hφ hcs v
  have hl : (∫ x, f x * fderiv ℝ φ x v) = ∫ x, f' x * fderiv ℝ φ x v :=
    integral_congr_ae (hf.mono fun x hx => by
      change f x * fderiv ℝ φ x v = f' x * fderiv ℝ φ x v
      exact congrArg (fun a => a * fderiv ℝ φ x v) hx)
  have hr : (∫ x, ⟪g x, v⟫_ℝ * φ x) = ∫ x, ⟪g' x, v⟫_ℝ * φ x :=
    integral_congr_ae (hg.mono fun x hx => by
      change ⟪g x, v⟫_ℝ * φ x = ⟪g' x, v⟫_ℝ * φ x
      exact congrArg (fun a => ⟪a, v⟫_ℝ * φ x) hx)
  rw [← hl, ← hr]
  exact h φ hφ hcs v

theorem add {f₁ f₂ : R3 → ℝ} {g₁ g₂ : R3 → R3}
    (h₁ : HasWeakGradient f₁ g₁) (h₂ : HasWeakGradient f₂ g₂)
    (hf₁ : LocallyIntegrable f₁ vol3) (hf₂ : LocallyIntegrable f₂ vol3)
    (hg₁ : LocallyIntegrable g₁ vol3) (hg₂ : LocallyIntegrable g₂ vol3) :
    HasWeakGradient (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  intro φ hφ hcs v
  have hl₁ := integrable_test_direction hf₁ hφ hcs v
  have hl₂ := integrable_test_direction hf₂ hφ hcs v
  have hr₁ := integrable_gradient_test hg₁ hφ.continuous hcs v
  have hr₂ := integrable_gradient_test hg₂ hφ.continuous hcs v
  change (∫ x, (f₁ x + f₂ x) * fderiv ℝ φ x v) = - ∫ x, ⟪g₁ x + g₂ x, v⟫_ℝ * φ x
  simp only [add_mul, inner_add_left]
  rw [integral_add hl₁ hl₂, integral_add hr₁ hr₂, h₁ φ hφ hcs v, h₂ φ hφ hcs v]
  ring

theorem smul {f : R3 → ℝ} {g : R3 → R3} (h : HasWeakGradient f g) (c : ℝ) :
    HasWeakGradient (fun x => c * f x) (fun x => c • g x) := by
  intro φ hφ hcs v
  change (∫ x, (c * f x) * fderiv ℝ φ x v) = - ∫ x, ⟪c • g x, v⟫_ℝ * φ x
  simp only [real_inner_smul_left, mul_assoc, integral_const_mul]
  rw [h φ hφ hcs v]
  ring

/-- Distributional uniqueness already holds in L¹_loc. The use of
the vector-valued fundamental lemma avoids any uncountable a.e. intersection over directions. -/
theorem unique {f : R3 → ℝ} {g₁ g₂ : R3 → R3}
    (h₁ : HasWeakGradient f g₁) (h₂ : HasWeakGradient f g₂)
    (hg₁ : LocallyIntegrable g₁ vol3) (hg₂ : LocallyIntegrable g₂ vol3) :
    g₁ =ᵐ[vol3] g₂ := by
  apply ae_eq_of_integral_contDiff_smul_eq hg₁ hg₂
  intro φ hφ hcs
  apply ext_inner_left ℝ
  intro v
  have hi₁ := hg₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
  have hi₂ := hg₂.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
  have hc₁ := (innerSL ℝ v).integral_comp_comm hi₁
  have hc₂ := (innerSL ℝ v).integral_comp_comm hi₂
  change (∫ x, ⟪v, φ x • g₁ x⟫_ℝ) = ⟪v, ∫ x, φ x • g₁ x⟫_ℝ at hc₁
  change (∫ x, ⟪v, φ x • g₂ x⟫_ℝ) = ⟪v, ∫ x, φ x • g₂ x⟫_ℝ at hc₂
  have he :
      (∫ x, ⟪g₁ x, v⟫_ℝ * φ x) = ∫ x, ⟪g₂ x, v⟫_ℝ * φ x := by
    have he₁ := h₁ φ hφ hcs v
    have he₂ := h₂ φ hφ hcs v
    linarith only [he₁, he₂]
  rw [← hc₁, ← hc₂]
  simpa only [inner_weight] using he

theorem unique_l2 {f : R3 → ℝ} {g₁ g₂ : R3 → R3}
    (h₁ : HasWeakGradient f g₁) (h₂ : HasWeakGradient f g₂)
    (hg₁ : MemLp g₁ 2 vol3) (hg₂ : MemLp g₂ 2 vol3) :
    g₁ =ᵐ[vol3] g₂ :=
  h₁.unique h₂ (hg₁.locallyIntegrable (by norm_num)) (hg₂.locallyIntegrable (by norm_num))

theorem add_l2 {f₁ f₂ : R3 → ℝ} {g₁ g₂ : R3 → R3}
    (h₁ : HasWeakGradient f₁ g₁) (h₂ : HasWeakGradient f₂ g₂)
    (hf₁ : MemLp f₁ 2 vol3) (hf₂ : MemLp f₂ 2 vol3)
    (hg₁ : MemLp g₁ 2 vol3) (hg₂ : MemLp g₂ 2 vol3) :
    HasWeakGradient (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) :=
  h₁.add h₂ (hf₁.locallyIntegrable (by norm_num)) (hf₂.locallyIntegrable (by norm_num))
    (hg₁.locallyIntegrable (by norm_num)) (hg₂.locallyIntegrable (by norm_num))

end HasWeakGradient

/-- The classical gradient of a smooth function is its weak gradient.
This supplies an actual witness rather than a probe with assumed weak derivatives. -/
theorem classical_hasWeakGradient {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    HasWeakGradient f (gradient f) := by
  intro φ hφ hcs v
  have hfi : LocallyIntegrable f vol3 := hf.continuous.locallyIntegrable
  have hdi : LocallyIntegrable (fun x => fderiv ℝ f x v) vol3 :=
    (directional_cont hf v).locallyIntegrable
  have h₁ : Integrable (fun x => fderiv ℝ f x v * φ x) vol3 := by
    simpa only [smul_eq_mul, mul_comm] using
      hdi.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
  have h₂ := integrable_test_direction hfi hφ hcs v
  have h₃ : Integrable (fun x => f x * φ x) vol3 := by
    simpa only [smul_eq_mul, mul_comm] using
      hfi.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
  simpa only [inner_gradient_left] using
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
      (fun x _ => (hf.differentiable (by simp)).differentiableAt)
      (fun x _ => (hφ.differentiable (by simp)).differentiableAt)

/-- Non-vacuous model: a true smooth compactly supported test nonzero at the
origin, itself L² with an L² classical/weak gradient, and all L² weak-gradient
representatives of that test agree a.e. with it. -/
theorem probe :
    ∃ f : R3 → ℝ, ∃ g : R3 → R3,
      f 0 = 1 ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      MemLp f 2 vol3 ∧ MemLp g 2 vol3 ∧ HasWeakGradient f g ∧
      ∀ g', MemLp g' 2 vol3 → HasWeakGradient f g' → g' =ᵐ[vol3] g := by
  let b : ContDiffBump (0 : R3) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let f : R3 → ℝ := b
  have hf : ContDiff ℝ ∞ f := b.contDiff
  have hcs : HasCompactSupport f := b.hasCompactSupport
  have hf0 : f 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hgc : Continuous (gradient f) :=
    (toDual ℝ R3).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hgcs : HasCompactSupport (gradient f) :=
    (hcs.fderiv ℝ).comp_left (g := (toDual ℝ R3).symm) (map_zero _)
  have hfm : MemLp f 2 vol3 := hf.continuous.memLp_of_hasCompactSupport hcs
  have hgm : MemLp (gradient f) 2 vol3 := hgc.memLp_of_hasCompactSupport hgcs
  have hw := classical_hasWeakGradient hf
  exact ⟨f, gradient f, hf0, hf, hcs, hfm, hgm, hw, fun _ hg' hw' => hw'.unique_l2 hw hg' hgm⟩

end RealAnalysis.C2WeakGradient
