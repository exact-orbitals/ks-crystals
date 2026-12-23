module

public import Common.Analysis.ProbeFree

/-! # Limits of weak gradients -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace Convolution Pointwise
@[expose] public noncomputable section
namespace CoulombSystems.OneElectronH0
open RealAnalysis.WeakGradient RealAnalysis.H1

/-- L² convergence makes pairing with a fixed L² function continuous. -/
theorem tendsto_integral_inner_of_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → R3 → E} {g h : R3 → E}
    (hf : ∀ n, MemLp (f n) 2 vol3) (hg : MemLp g 2 vol3) (hh : MemLp h 2 vol3)
    (hlim : Tendsto (fun n => eLpNorm (f n - g) 2 vol3) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪f n x, h x⟫_ℝ) atTop (𝓝 (∫ x, ⟪g x, h x⟫_ℝ)) := by
  let F : ℕ → Lp E 2 vol3 := fun n => (hf n).toLp (f n)
  let G : Lp E 2 vol3 := hg.toLp g
  let H : Lp E 2 vol3 := hh.toLp h
  have hF : Tendsto F atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simp only [Function.comp_def, ENNReal.toReal_zero] at ht
    refine ht.congr fun n => ?_
    rw [show F n - G = (hf n |>.sub hg).toLp (f n - g) from (MemLp.toLp_sub _ _).symm,
      Lp.norm_toLp]
  have hpair := hF.inner (tendsto_const_nhds (x := H)) (𝕜 := ℝ)
  have he : ∀ n, ⟪F n, H⟫_ℝ = ∫ x, ⟪f n x, h x⟫_ℝ := by
    intro n
    rw [L2.inner_def]
    refine integral_congr_ae (((hf n).coeFn_toLp.and hh.coeFn_toLp).mono fun x hx => ?_)
    simp only [F, H] at hx ⊢
    rw [hx.1, hx.2]
  have he0 : ⟪G, H⟫_ℝ = ∫ x, ⟪g x, h x⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hg.coeFn_toLp.and hh.coeFn_toLp).mono fun x hx => ?_)
    simp only [G, H] at hx ⊢
    rw [hx.1, hx.2]
  simpa only [he, he0] using hpair

/-- The L² graph of the distributional gradient is closed. -/
theorem weakGradient_of_eLpNorm_tendsto {f : ℕ → R3 → ℝ} {G : ℕ → R3 → R3}
    {f₀ : R3 → ℝ} {G₀ : R3 → R3}
    (hf : ∀ n, MemLp (f n) 2 vol3) (hG : ∀ n, MemLp (G n) 2 vol3)
    (hf₀ : MemLp f₀ 2 vol3) (hG₀ : MemLp G₀ 2 vol3)
    (hw : ∀ n, HasWeakGradient (f n) (G n))
    (hflim : Tendsto (fun n => eLpNorm (f n - f₀) 2 vol3) atTop (𝓝 0))
    (hGlim : Tendsto (fun n => eLpNorm (G n - G₀) 2 vol3) atTop (𝓝 0)) :
    HasWeakGradient f₀ G₀ := by
  intro φ hφ hcs w
  have hdcont : Continuous (fun x => fderiv ℝ φ x w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hφ.continuous_fderiv (by simp))
  have hd : MemLp (fun x => fderiv ℝ φ x w) 2 vol3 :=
    hdcont.memLp_of_hasCompactSupport (hcs.fderiv_apply ℝ w)
  have hφL2 : MemLp φ 2 vol3 := hφ.continuous.memLp_of_hasCompactSupport hcs
  have hwL2 : MemLp (fun x => φ x • w) 2 vol3 := by
    apply hφL2.of_le_mul (hφ.continuous.smul continuous_const).aestronglyMeasurable
      (c := ‖w‖)
    exact Eventually.of_forall fun x => by simp [norm_smul, mul_comm]
  have hl := tendsto_integral_inner_of_eLpNorm hf hf₀ hd hflim
  have hr := (tendsto_integral_inner_of_eLpNorm hG hG₀ hwL2 hGlim).neg
  simp only [RCLike.inner_apply, conj_trivial] at hl
  simp only [real_inner_smul_right] at hr
  have hs : ∀ n, (∫ x, fderiv ℝ φ x w * f n x) = -(∫ x, φ x * ⟪G n x, w⟫_ℝ) := by
    intro n
    simpa only [mul_comm] using hw n φ hφ hcs w
  have heq := tendsto_nhds_unique hl (hr.congr fun n => (hs n).symm)
  simpa only [mul_comm] using heq

end CoulombSystems.OneElectronH0
