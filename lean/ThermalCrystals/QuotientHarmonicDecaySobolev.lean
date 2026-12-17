import ThermalCrystals.InteriorHarmonicExcess
import Common.Analysis.SobolevFormBound
import Common.Analysis.TwoCentrePoincareConvex

/-! Quantitative local estimates for genuine weak gradients. -/
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal ContDiff InnerProductSpace Convolution
noncomputable section
namespace ThermalCrystals.HarmonicDecay
open CoulombSystems RealAnalysis.C2WeakGradient RealAnalysis.H1

theorem integral_sq_eq_lpNorm_sq {μ : Measure Phys} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : Phys → E}
    (hf : MemLp f 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = lpNorm f 2 μ ^ 2 := by
  rw [←toReal_eLpNorm,←Lp.norm_toLp f hf]
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx,real_inner_self_eq_norm_sq])

/-- Compact smooth approximation in both H¹ factors. Convolution also contracts
the gradient L² norm and supplies pointwise convergence a.e. of the values. -/
theorem smooth_approximation {u : Phys → ℝ} {G : Phys → Phys}
    (hu : IsH1Gradient u G) (hc : HasCompactSupport u) :
    ∃ φ : ℕ → Phys → ℝ, (∀ n, φ n ∈ testFns univ) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => φ n x) atTop (𝓝 (u x))) ∧
      Tendsto (fun n => eLpNorm (φ n-u) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (gradient (φ n)-G) 2 volume) atTop (𝓝 0) ∧
      ∀ n, lpNorm (gradient (φ n)) 2 volume ≤ lpNorm G 2 volume := by
  obtain ⟨δ,hδ,hU⟩ := BoundedCompact.convolution_mem_testFns (hu.1.locallyIntegrable (by norm_num))
    hc isOpen_univ (subset_univ _)
  let b (n : ℕ) : ContDiffBump (0 : Phys) := ⟨δ/((n:ℝ)+1)/2, δ/((n:ℝ)+1), by positivity, by
    have : 0 < δ/((n:ℝ)+1) := by positivity
    linarith⟩
  have hb (n : ℕ) : (b n).rOut ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ using 1 <;> simp [b,div_eq_mul_inv]
  have hi : ∀ᶠ n in atTop, (b n).rOut ≤ 2*(b n).rIn := .of_forall fun n => by dsimp [b]; linarith
  let φ (n : ℕ) := u ⋆[lsmul ℝ ℝ,vol3] (b n).normed vol3
  have hf (n : ℕ) : φ n = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] u := by apply convolution_symm; ext; simp
  have hg (n : ℕ) : gradient (φ n) = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] G :=
    BoundedCompact.gradient_convolution (hu.1.locallyIntegrable (by norm_num))
      (hu.2.1.locallyIntegrable (by norm_num)) hu.2.2 (b n).contDiff_normed (b n).hasCompactSupport_normed
  refine ⟨φ,fun n => hU _ (hb n),?_,?_,?_,?_⟩
  · simpa only [hf] using ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hi
      (hu.1.locallyIntegrable (by norm_num))
  · simpa only [hf] using BoundedCompact.convolution_tendsto_l2 hu.1 hr hi
  · simpa only [hg] using BoundedCompact.convolution_tendsto_l2 hu.2.1 hr hi
  · intro n
    rw [hg]
    obtain ⟨ht,h⟩ := BoundedCompact.integral_norm_convolution_sq_le hu.2.1 (b n)
    rw [integral_sq_eq_lpNorm_sq ht,integral_sq_eq_lpNorm_sq hu.2.1] at h
    exact (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp h

/-- The Euclidean critical Sobolev inequality for compactly supported weak H¹ data. -/
theorem sobolev_compact_h1 : ∃ S ≥ (0:ℝ), ∀ {u : Phys → ℝ} {G : Phys → Phys},
    IsH1Gradient u G → HasCompactSupport u →
    eLpNorm u 6 volume ≤ ENNReal.ofReal (S*lpNorm G 2 volume) := by
  obtain ⟨S,hS,hSob⟩ := SobolevFormBound.sobolev_sq
  refine ⟨Real.sqrt S,Real.sqrt_nonneg _,?_⟩
  intro u G hu hc
  obtain ⟨φ,hφ,ha,_,_,hbound⟩ := smooth_approximation hu hc
  apply Lp.eLpNorm_le_of_ae_tendsto _ (fun n => (hφ n).1.continuous.aestronglyMeasurable)
    hu.1.aestronglyMeasurable ha
  apply Filter.Eventually.of_forall
  intro n
  have h6 : MemLp (φ n) 6 volume := (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2.1
  rw [←ofReal_lpNorm h6]
  apply ENNReal.ofReal_le_ofReal
  have h := hSob (φ n) (hφ n)
  rw [integral_sq_eq_lpNorm_sq (ProbeFree.test_gradient_memLp (hφ n)),toReal_eLpNorm] at h
  apply (le_trans _ (mul_le_mul_of_nonneg_left (hbound n) (Real.sqrt_nonneg S)))
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg S) lpNorm_nonneg)).mp
  rwa [mul_pow,Real.sq_sqrt hS]

private theorem restricted_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Phys → E} {g : Phys → E} (B : Set Phys)
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (h : Tendsto (fun n => eLpNorm (f n-g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ((hf n).restrict (s := B)).toLp (f n)) atTop (𝓝 ((hg.restrict (s := B)).toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem inner_one {μ : Measure Phys} [IsFiniteMeasure μ] {f : Phys → ℝ} (hf : MemLp f 2 μ) :
    inner ℝ (Lp.const 2 μ (1:ℝ)) (hf.toLp f) = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := (1:ℝ)), hf.coeFn_toLp] with x h1 hx
  rw [h1,hx]
  simp

/-- Poincaré inequality on every physical ball for compactly supported H¹
functions, without imposing a trace condition on the boundary of the ball. -/
theorem weak_ball_poincare {u : Phys → ℝ} {G : Phys → Phys} (hu : IsH1Gradient u G)
    (hc : HasCompactSupport u) (c : Phys) {r : ℝ} (hr : 0 ≤ r) :
    lpNorm (fun x => u x - ⨍ y in ball c r, u y) 2 (volume.restrict (ball c r)) ≤
      4*r*lpNorm G 2 (volume.restrict (ball c r)) := by
  obtain ⟨φ,hφ,_,hf,hg,_⟩ := smooth_approximation hu hc
  let B := ball c r
  let ν := (volume : Measure Phys).restrict B
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let X n := ((ProbeFree.test_memLp (hφ n)).restrict (s := B)).toLp (φ n)
  let Y := (hu.1.restrict (s := B)).toLp u
  have hv : Tendsto X atTop (𝓝 Y) := restricted_tendsto B (fun n => ProbeFree.test_memLp (hφ n)) hu.1 hf
  have hG := restricted_tendsto B (fun n => ProbeFree.test_gradient_memLp (hφ n)) hu.2.1 hg
  let av (f : Phys → ℝ) := ⨍ x in B, f x
  have ha : Tendsto (fun n => av (φ n)) atTop (𝓝 (av u)) := by
    have hi := (tendsto_const_nhds (x := Lp.const 2 ν (1:ℝ))).inner (𝕜 := ℝ) hv
    simp only [X,Y,inner_one] at hi
    simpa only [av,setAverage_eq,smul_eq_mul] using hi.const_mul (volume.real B)⁻¹
  let Z (f : Phys → ℝ) (h : MemLp f 2 ν) := h.toLp f - Lp.const 2 ν (av f)
  have hZ (f : Phys → ℝ) (h : MemLp f 2 ν) : ‖Z f h‖ = lpNorm (fun x => f x-av f) 2 ν := by
    have hrep : ((Z f h : Lp ℝ 2 ν) : Phys → ℝ) =ᵐ[ν] fun x => f x-av f := by
      filter_upwards [Lp.coeFn_sub (h.toLp f) (Lp.const 2 ν (av f)),h.coeFn_toLp,
        Lp.coeFn_const (p := 2) (μ := ν) (c := av f)] with x hs hx hk
      simp only [Z,hs,Pi.sub_apply,hx,hk,Function.const_apply]
    rw [Lp.norm_def,eLpNorm_congr_ae hrep,toReal_eLpNorm]
  have hZlim := (hv.sub (((Lp.constL 2 ν ℝ).continuous.tendsto _).comp ha)).norm
  have hfine (n : ℕ) : ‖Z (φ n) ((ProbeFree.test_memLp (hφ n)).restrict (s:=B))‖ ≤
      4*r*‖((ProbeFree.test_gradient_memLp (hφ n)).restrict (s:=B)).toLp _‖ := by
    obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hφ n).2.1 (hφ n).1 (by simp)
    have h := TwoCentre.PoincareConvex.poincare_ball volume c r hK.lipschitzOnWith
    rw [hZ]
    have hn := ((ProbeFree.test_memLp (hφ n)).restrict (s:=B)).sub (memLp_const (av (φ n)))
    have hcast : (∫ x in B, (φ n x-av (φ n))^2) = lpNorm (fun x => φ n x-av (φ n)) 2 ν ^ 2 := by
      have hi := integral_sq_eq_lpNorm_sq hn
      simp only [Real.norm_eq_abs,sq_abs,Pi.sub_apply] at hi
      exact hi
    have hgcast := integral_sq_eq_lpNorm_sq ((ProbeFree.test_gradient_memLp (hφ n)).restrict (s:=B))
    have hgrad (x : Phys) : ‖fderiv ℝ (φ n) x‖ = ‖gradient (φ n) x‖ := by simp [gradient]
    simp only [hgrad] at h
    change (∫ x in B, (φ n x-av (φ n))^2) ≤ _ * r^2 * ∫ x in B, ‖gradient (φ n) x‖^2 at h
    rw [hcast,hgcast] at h
    have hdim : Module.finrank ℝ Phys = 3 := by simp
    rw [hdim] at h
    apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (norm_nonneg _))).mp
    rw [Lp.norm_toLp,toReal_eLpNorm]
    exact h.trans_eq (by ring)
  change _ ≤ 4*r*(eLpNorm G 2 ν).toReal
  rw [←hZ u (hu.1.restrict (s:=B)),←Lp.norm_toLp G (hu.2.1.restrict (s:=B))]
  exact le_of_tendsto_of_tendsto' hZlim (hG.norm.const_mul (4*r)) hfine

end ThermalCrystals.HarmonicDecay
