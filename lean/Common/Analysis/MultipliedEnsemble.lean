import Common.Analysis.Defs

/-! # Shared analysis lemmas: MultipliedEnsemble

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace CoulombSystems

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- (1b) Product rule for a smooth multiplier `m` and a weak-gradient function `φ`. -/
theorem hasWeakGradient_mul_smooth {m φ : R3 → ℝ} {g : R3 → R3}
    (hm : ContDiff ℝ ∞ m) (hf : LocallyIntegrable φ vol3) (hg : LocallyIntegrable g vol3)
    (hw : HasWeakGradient φ g) :
    HasWeakGradient (m * φ) (fun x => m x • g x + φ x • gradient m x) := by
  intro ψ hψ hcs v
  have hmc : Continuous m := hm.continuous
  have hgc : Continuous (gradient m) :=
    (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hm.continuous_fderiv (by simp))
  have hdmv : Continuous (fun x => ⟪gradient m x, v⟫_ℝ) :=
    hgc.inner continuous_const
  have hmψd : ContDiff ℝ ∞ (m * ψ) := hm.mul hψ
  have hmψcs : HasCompactSupport (m * ψ) := hcs.mul_left
  have hw_mψ := hw (m * ψ) hmψd hmψcs v
  have hderiv : ∀ x, φ x * fderiv ℝ (m * ψ) x v =
      (m * φ) x * fderiv ℝ ψ x v + φ x * (⟪gradient m x, v⟫_ℝ * ψ x) := by
    intro x
    have hm_diff : HasFDerivAt m (fderiv ℝ m x) x :=
      ((hm.differentiable (by simp)) x).hasFDerivAt
    have hψ_diff : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
      ((hψ.differentiable (by simp)) x).hasFDerivAt
    have hmul := hm_diff.mul hψ_diff
    rw [hmul.fderiv]
    change φ x * (m x * fderiv ℝ ψ x v + ψ x * fderiv ℝ m x v) = _
    have him : fderiv ℝ m x v = ⟪gradient m x, v⟫_ℝ :=
      (inner_gradient_left (f := m) (x := x) (y := v)).symm
    rw [him]
    change φ x * (m x * fderiv ℝ ψ x v + ψ x * ⟪gradient m x, v⟫_ℝ) =
      (m x * φ x) * fderiv ℝ ψ x v + φ x * (⟪gradient m x, v⟫_ℝ * ψ x)
    ring
  have hleft_int1 : Integrable (fun x => (m * φ) x * fderiv ℝ ψ x v) vol3 :=
    integrable_test_direction (hf.continuous_smul hmc) hψ hcs v
  have hleft_int2 : Integrable (fun x => φ x * (⟪gradient m x, v⟫_ℝ * ψ x)) vol3 := by
    have hi := hf.integrable_smul_left_of_hasCompactSupport (hdmv.mul hψ.continuous) hcs.mul_left
    refine hi.congr (Eventually.of_forall fun x => ?_)
    change (⟪gradient m x, v⟫_ℝ * ψ x) • φ x = φ x * (⟪gradient m x, v⟫_ℝ * ψ x)
    rw [smul_eq_mul, mul_comm]
  have hl_split : (∫ x, φ x * fderiv ℝ (m * ψ) x v) =
      (∫ x, (m * φ) x * fderiv ℝ ψ x v) + ∫ x, φ x * (⟪gradient m x, v⟫_ℝ * ψ x) := by
    simp_rw [hderiv]
    exact integral_add hleft_int1 hleft_int2
  have hr_int1 : Integrable (fun x => (m x * ⟪g x, v⟫_ℝ) * ψ x) vol3 := by
    have hi := integrable_gradient_test hg (hmc.mul hψ.continuous) hcs.mul_left v
    refine hi.congr (Eventually.of_forall fun x => ?_)
    change ⟪g x, v⟫_ℝ * (m x * ψ x) = (m x * ⟪g x, v⟫_ℝ) * ψ x
    ring
  have hr_eq1 : (∫ x, ⟪g x, v⟫_ℝ * (m * ψ) x) = ∫ x, (m x * ⟪g x, v⟫_ℝ) * ψ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ⟪g x, v⟫_ℝ * (m x * ψ x) = (m x * ⟪g x, v⟫_ℝ) * ψ x
    ring
  have hr_int_tot : (∫ x, ⟪m x • g x + φ x • gradient m x, v⟫_ℝ * ψ x) =
      (∫ x, (m x * ⟪g x, v⟫_ℝ) * ψ x) + ∫ x, φ x * (⟪gradient m x, v⟫_ℝ * ψ x) := by
    have hpt : ∀ x, ⟪m x • g x + φ x • gradient m x, v⟫_ℝ * ψ x =
        (m x * ⟪g x, v⟫_ℝ) * ψ x + φ x * (⟪gradient m x, v⟫_ℝ * ψ x) := by
      intro x
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    simp_rw [hpt]
    exact integral_add hr_int1 hleft_int2
  change (∫ x, (m * φ) x * fderiv ℝ ψ x v) =
    - ∫ x, ⟪m x • g x + φ x • gradient m x, v⟫_ℝ * ψ x
  linarith [hw_mψ, hl_split, hr_eq1, hr_int_tot]

/-- (2) Multiplying an `H¹` function by a smooth bounded function with bounded gradient yields
an `H¹` function with weak gradient `m • g + φ • ∇m`. -/
theorem isH1Gradient_mul_smooth {m φ : R3 → ℝ} {g : R3 → R3}
    (h : IsH1Gradient φ g) (hm : ContDiff ℝ ∞ m)
    {M₀ M₁ : ℝ} (hm0 : ∀ x, |m x| ≤ M₀) (hm1 : ∀ x, ‖gradient m x‖ ≤ M₁) :
    IsH1Gradient (m * φ) (fun x => m x • g x + φ x • gradient m x) := by
  have hmc : Continuous m := hm.continuous
  have hgc : Continuous (gradient m) :=
    (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hm.continuous_fderiv (by simp))
  have hm_top : MemLp m ⊤ vol3 :=
    memLp_top_of_bound hmc.aestronglyMeasurable M₀
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hm0 x)
  have hgm_top : MemLp (gradient m) ⊤ vol3 :=
    memLp_top_of_bound hgc.aestronglyMeasurable M₁ (Eventually.of_forall hm1)
  refine ⟨hm_top.mul h.1, (hm_top.smul h.2.1).add (h.1.smul hgm_top), ?_⟩
  exact hasWeakGradient_mul_smooth hm (h.1.locallyIntegrable (by norm_num))
    (h.2.1.locallyIntegrable (by norm_num)) h.2.2

end CoulombSystems
