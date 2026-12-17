import Common.Analysis.OneElectronH0
import Common.Analysis.AbsGradient
import Common.Analysis.MultipliedEnsemble
import Common.Analysis.TestFnOps

/-! # Shared analysis lemmas: Truncation

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff Convolution ENNReal InnerProductSpace

noncomputable section

namespace CoulombSystems.Truncation

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- Division by the absolute value is the real sign, including at zero. -/
theorem div_abs_eq_sign (t : ℝ) : t / |t| = (SignType.sign t : ℝ) := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp [sign_neg h, abs_of_neg h, h.ne]
  · simp [h]
  · simp [sign_pos h, abs_of_pos h, h.ne']

/-- The general H¹ absolute-value rule, specialized from the finite-family Euclidean norm rule. -/
theorem isH1Gradient_abs {f : R3 → ℝ} {g : R3 → R3} (hf : IsH1Gradient f g) :
    IsH1Gradient (fun x => |f x|) (fun x => (SignType.sign (f x) : ℝ) • g x) := by
  let f₁ : Fin 1 → R3 → ℝ := fun _ => f
  let g₁ : Fin 1 → R3 → R3 := fun _ => g
  have h := OneElectronH0.finite_norm_isH1Gradient (f := f₁) (G := g₁) (fun _ => hf)
  have hfun : (fun x => Real.sqrt (∑ i, f₁ i x ^ 2)) = fun x => |f x| := by
    funext x
    simp [f₁, Real.sqrt_sq_eq_abs]
  have hgrad : OneElectronH0.rootGrad 0 f₁ g₁ =
      fun x => (SignType.sign (f x) : ℝ) • g x := by
    funext x
    simp [OneElectronH0.rootGrad, f₁, g₁, Real.sqrt_sq_eq_abs, div_abs_eq_sign]
  rw [hfun, hgrad] at h
  exact h

/-- Composition with a smooth one-Lipschitz profile preserves H¹ and has the stated weak
gradient. Mollification reduces this to the smooth chain rule. -/
theorem isH1Gradient_comp_smooth {H H' : ℝ → ℝ} {f : R3 → ℝ} {g : R3 → R3}
    (hH : ContDiff ℝ ∞ H) (hH' : ∀ t, HasDerivAt H (H' t) t) (hH'c : Continuous H')
    (hLip : LipschitzWith 1 H) (hH0 : H 0 = 0) (hb : ∀ t, |H' t| ≤ 1)
    (hf : IsH1Gradient f g) :
    IsH1Gradient (fun x => H (f x)) (fun x => H' (f x) • g x) := by
  let b : ℕ → ContDiffBump (0 : R3) := fun n =>
    { rIn := (1 / ((n : ℝ) + 1)) / 2
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith }
  have hbr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hb1 : ∀ n, (b n).rOut ≤ 1 := fun n => by
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hb2 : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    Eventually.of_forall fun n => by dsimp [b]; linarith
  let F : ℕ → R3 → ℝ := fun n =>
    (b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f
  let G : ℕ → R3 → R3 := fun n =>
    (b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g
  have hF : ∀ n, IsH1Gradient (F n) (G n) := fun n => OneElectronH0.mollify_isH1Gradient hf (b n)
  have hFC : ∀ n, ContDiff ℝ ∞ (F n) := fun n =>
    ((b n).hasCompactSupport_normed (μ := vol3)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b n).contDiff_normed
      (hf.1.locallyIntegrable (by norm_num))
  have hgrad : ∀ n, gradient (F n) = G n := fun n => funext fun x =>
    OneElectronH0.gradient_mollify hf.1 hf.2.1 hf.2.2 (b n) x
  have hcomp : ∀ n, IsH1Gradient (fun x => H (F n x)) (fun x => H' (F n x) • G n x) := by
    intro n
    have hmem : MemLp (fun x => H (F n x)) 2 vol3 := by
      simpa only [Function.comp_def] using hLip.comp_memLp hH0 (hF n).1
    have hcoef : AEStronglyMeasurable (fun x => H' (F n x)) vol3 :=
      hH'c.comp_aestronglyMeasurable (hF n).1.aestronglyMeasurable
    have hgmem : MemLp (fun x => H' (F n x) • G n x) 2 vol3 :=
      OneElectronH0.memLp_smul_of_abs_le hcoef (hF n).2.1
        (Eventually.of_forall fun x => hb (F n x))
    refine ⟨hmem, hgmem, ?_⟩
    have hw := AbsGradient.hasWeakGradient_comp hH hH' (hFC n)
    rw [hgrad n] at hw
    exact hw
  have hfH : MemLp (fun x => H (f x)) 2 vol3 := by
    simpa only [Function.comp_def] using hLip.comp_memLp hH0 hf.1
  have hgH : MemLp (fun x => H' (f x) • g x) 2 vol3 :=
    OneElectronH0.memLp_smul_of_abs_le
      (hH'c.comp_aestronglyMeasurable hf.1.aestronglyMeasurable) hf.2.1
      (Eventually.of_forall fun x => hb (f x))
  have hFlim : Tendsto (fun n => eLpNorm (F n - f) 2 vol3) atTop (𝓝 0) :=
    OneElectronH0.mollify_L2_tendsto b hb1 hbr hf.1
  have hGlim : Tendsto (fun n => eLpNorm (G n - g) 2 vol3) atTop (𝓝 0) :=
    OneElectronH0.mollify_L2_tendsto b hb1 hbr hf.2.1
  have hfunlim : Tendsto
      (fun n => eLpNorm ((fun x => H (F n x)) - (fun x => H (f x))) 2 vol3) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFlim
      (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae ((hcomp n).1.sub hfH).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa [Pi.sub_apply, Real.norm_eq_abs, ← Real.dist_eq] using
        hLip.dist_le_mul (F n x) (f x)
  have hFt : ∀ᵐ x ∂vol3, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := vol3) hbr hb2
      (hf.1.locallyIntegrable (by norm_num))
  have hgradlim : Tendsto
      (fun n => eLpNorm ((fun x => H' (F n x) • G n x) - (fun x => H' (f x) • g x)) 2 vol3)
      atTop (𝓝 0) :=
    OneElectronH0.smul_varying_eLpNorm_tendsto
      (fun n => hH'c.comp_aestronglyMeasurable (hF n).1.aestronglyMeasurable)
      (hH'c.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
      (fun n => (hF n).2.1) hf.2.1
      (fun n => Eventually.of_forall fun x => hb (F n x))
      (Eventually.of_forall fun x => hb (f x))
      (hFt.mono fun x hx => hH'c.continuousAt.tendsto.comp hx) hGlim
  exact ⟨hfH, hgH, OneElectronH0.weakGradient_of_eLpNorm_tendsto
    (fun n => (hcomp n).1) (fun n => (hcomp n).2.1) hfH hgH
    (fun n => (hcomp n).2.2) hfunlim hgradlim⟩

/-- The flat profiles are one-Lipschitz. -/
theorem flatApprox_lipschitz (n : ℕ) : LipschitzWith 1 (AbsGradient.flatApprox n) := by
  apply lipschitzWith_of_nnNorm_deriv_le
    ((AbsGradient.flatApprox_contDiff n).differentiable (by simp))
  intro t
  rw [(AbsGradient.flatApprox_hasDerivAt n t).deriv]
  exact_mod_cast AbsGradient.abs_flatApprox'_le n t

/-- An H¹ weak gradient vanishes almost everywhere on the zero set of its function. -/
theorem weakGradient_eq_zero_on_zeroSet {f : R3 → ℝ} {g : R3 → R3}
    (hf : IsH1Gradient f g) : ∀ᵐ x ∂vol3, f x = 0 → g x = 0 := by
  let a : R3 → ℝ := fun x => if f x = 0 then 1 else 0
  have hcomp : ∀ n, IsH1Gradient (fun x => AbsGradient.flatApprox n (f x))
      (fun x => AbsGradient.flatApprox' n (f x) • g x) := fun n =>
    isH1Gradient_comp_smooth (AbsGradient.flatApprox_contDiff n)
      (AbsGradient.flatApprox_hasDerivAt n) (AbsGradient.flatApprox'_continuous n)
      (flatApprox_lipschitz n) (by simp [AbsGradient.flatApprox])
      (AbsGradient.abs_flatApprox'_le n) hf
  have haMeas : AEStronglyMeasurable a vol3 := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (AbsGradient.flatApprox'_continuous n).comp_aestronglyMeasurable
        hf.1.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      simpa only [a] using AbsGradient.tendsto_flatApprox' (f x)
  have haBound : ∀ x, |a x| ≤ 1 := fun x => by
    dsimp [a]
    split_ifs <;> simp
  have hGa : MemLp (fun x => a x • g x) 2 vol3 :=
    OneElectronH0.memLp_smul_of_abs_le haMeas hf.2.1
      (Eventually.of_forall haBound)
  have hfunlim : Tendsto
      (fun n => eLpNorm ((fun x => AbsGradient.flatApprox n (f x)) - (fun _ => 0)) 2 vol3)
      atTop (𝓝 0) := by
    apply OneElectronH0.eLpNorm_tendsto_of_dominated
      (fun n => (hcomp n).1.sub MemLp.zero) hf.1.norm.integrable_sq
    · intro n
      exact Eventually.of_forall fun x => by
        have h := (flatApprox_lipschitz n).norm_sub_le (f x) 0
        have h' : ‖AbsGradient.flatApprox n (f x)‖ ≤ ‖f x‖ := by
          simpa [AbsGradient.flatApprox] using h
        simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h'
    · exact Eventually.of_forall fun x => by
        simpa using AbsGradient.tendsto_flatApprox (f x)
  have hgradlim : Tendsto
      (fun n => eLpNorm ((fun x => AbsGradient.flatApprox' n (f x) • g x) -
        (fun x => a x • g x)) 2 vol3) atTop (𝓝 0) := by
    have h := OneElectronH0.smul_fixed_eLpNorm_tendsto
      (a := fun n x => AbsGradient.flatApprox' n (f x) - a x) (v := g) (C := 2)
      (fun n => ((AbsGradient.flatApprox'_continuous n).comp_aestronglyMeasurable
        hf.1.aestronglyMeasurable).sub haMeas) hf.2.1
      (fun n => Eventually.of_forall fun x => by
        exact (abs_sub _ _).trans (by
          linarith [AbsGradient.abs_flatApprox'_le n (f x), haBound x]))
      (Eventually.of_forall fun x => by
        simpa [a] using (AbsGradient.tendsto_flatApprox' (f x)).sub_const (a x))
    have he : (fun n => eLpNorm ((fun x => AbsGradient.flatApprox' n (f x) • g x) -
        (fun x => a x • g x)) 2 vol3) =
        (fun n => eLpNorm (fun x =>
          (AbsGradient.flatApprox' n (f x) - a x) • g x) 2 vol3) := by
      funext n
      congr 1
      funext x
      exact (sub_smul _ _ _).symm
    rw [he]
    exact h
  have hw : HasWeakGradient (fun _ => 0) (fun x => a x • g x) :=
    OneElectronH0.weakGradient_of_eLpNorm_tendsto
      (fun n => (hcomp n).1) (fun n => (hcomp n).2.1) MemLp.zero hGa
      (fun n => (hcomp n).2.2) hfunlim hgradlim
  have hzero := hw.unique HasWeakGradient.zero
    (hGa.locallyIntegrable (by norm_num)) locallyIntegrable_zero
  filter_upwards [hzero] with x hx hfx
  simpa [a, hfx] using hx

/-- A cutoff equal to one near `K` has zero gradient on `K`. -/
theorem gradient_eq_zero_of_cutoff_one {χ : R3 → ℝ} {K : Set R3}
    (hχ : {x | χ x = 1} ∈ 𝓝ˢ K) : ∀ x ∈ K, gradient χ x = 0 := by
  intro x hx
  have he : χ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [mem_nhdsSet_iff_forall.mp hχ x hx] with y hy
    exact hy
  rw [he.gradient_eq]
  simp

end CoulombSystems.Truncation
