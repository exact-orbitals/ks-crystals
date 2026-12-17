import ThermalCrystals.InteriorLocalEnergy
import Common.Analysis.TwoCentrePoincareConvex
import Common.Analysis.NaturalFormDomain.WeakCalc

open MeasureTheory Filter Set Topology Metric InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal Convolution
noncomputable section
namespace ThermalCrystals.Interior
open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems TwoCentre.PoincareConvex

private theorem segment_L1 {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (x y : Phys) :
    |f x-f y| ≤ ‖x-y‖ * ∫ t in Ioc (0:ℝ) 1,
      ‖fderiv ℝ f (y+t • (x-y))‖ := by
  let p := fun t : ℝ => y+t • (x-y)
  let d := fun t : ℝ => fderiv ℝ f (p t) (x-y)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hD := (hf.continuous_fderiv (by simp)).comp hp
  have hd : Continuous d := (ContinuousLinearMap.apply ℝ ℝ (x-y)).continuous.comp hD
  have ht (t : ℝ) : HasDerivAt (f ∘ p) (d t) t := by
    have hp' : HasDerivAt p (x-y) t := by
      simpa [p] using ((hasDerivAt_id t).smul_const (x-y)).const_add y
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f ∘ p) (a:=0) (b:=1)
    (fun t _ => ht t) (hd.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  simp only [Function.comp_apply,p,one_smul,add_sub_cancel,zero_smul,add_zero] at he
  rw [← he,← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ ?_)
  · exact hd.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (hD.norm.const_mul _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro t
    simpa [d,mul_comm] using (fderiv ℝ f (p t)).le_opNorm (x-y)

/-- Pairwise relative L¹ Poincaré on a physical three-ball. -/
theorem ball_pairwise_L1_smooth {c : Phys} {r : ℝ} (hr : 0 ≤ r) {f : Phys → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    let B := ball c r
    let ν := volume.restrict B
    (∫ q : Phys × Phys, |f q.1-f q.2| ∂(ν.prod ν)) ≤
      16*r*volume.real B*(∫ x in B, ‖gradient f x‖) := by
  intro B ν
  have hm : MeasurableSet B := measurableSet_ball
  have hmem : ∀ᵐ q ∂(ν.prod ν), q ∈ B ×ˢ B := by
    dsimp [ν]; rw [Measure.prod_restrict]; exact ae_restrict_mem (hm.prod hm)
  let G := B.indicator fun z => ENNReal.ofReal ‖fderiv ℝ f z‖
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp (measurable_fderiv ℝ f).norm).indicator hm
  have hgrad : Continuous fun x => ‖fderiv ℝ f x‖ := (hf.continuous_fderiv (by simp)).norm
  have hseg : ∀ᵐ q ∂(ν.prod ν), ENNReal.ofReal |f q.1-f q.2| ≤
      ENNReal.ofReal (2*r)*(∫⁻ t in Ioc (0:ℝ) 1, G (q.2+t • (q.1-q.2))) := by
    filter_upwards [hmem] with q hq
    have hI : (∫⁻ t in Ioc (0:ℝ) 1, G (q.2+t • (q.1-q.2))) =
        ENNReal.ofReal (∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ f (q.2+t • (q.1-q.2))‖) := by
      have hc : Continuous fun t : ℝ => ‖fderiv ℝ f (q.2+t • (q.1-q.2))‖ :=
        hgrad.comp (by fun_prop)
      rw [ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => norm_nonneg _)]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact indicator_of_mem (segment_mem (convex_ball c r) hq.1 hq.2 ht.1.le ht.2) _
    rw [hI,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (segment_L1 hf _ _).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _))
    rw [← dist_eq_norm]
    have h := dist_triangle_right q.1 q.2 c
    have ha := Metric.mem_ball.mp hq.1
    have hb := Metric.mem_ball.mp hq.2
    linarith
  have hFm : Measurable fun q : Phys × Phys => ∫⁻ t in Ioc (0:ℝ) 1, G (q.2+t • (q.1-q.2)) :=
    (hG.comp continuous_segment.measurable).lintegral_prod_right'
  have h := lintegral_mono_ae hseg
  rw [lintegral_const_mul _ hFm] at h
  have hgint : (∫⁻ z, G z) = ENNReal.ofReal (∫ x in B, ‖fderiv ℝ f x‖) := by
    rw [show (∫⁻ z, G z) = _ from lintegral_indicator hm _,← ofReal_integral_eq_lintegral_ofReal]
    · exact hgrad.continuousOn.integrableOn_compact (isCompact_closedBall c r) |>.mono_set ball_subset_closedBall
    · exact .of_forall fun _ => norm_nonneg _
  have hmain := h.trans (mul_le_mul_right (lintegral_segment_le volume B hG) _)
  have hfi : Integrable (fun q : Phys × Phys => |f q.1-f q.2|) (ν.prod ν) := by
    rw [show ν.prod ν = _ from Measure.prod_restrict B B]
    apply IntegrableOn.mono_set _ (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    exact ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).abs.continuousOn.integrableOn_compact ((isCompact_closedBall c r).prod (isCompact_closedBall c r))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall fun q => abs_nonneg _),hgint,
    ← ofReal_measureReal measure_ball_lt_top.ne] at hmain
  have hright : ENNReal.ofReal (2*r) * (2^Module.finrank ℝ Phys * ENNReal.ofReal (volume.real B) *
      ENNReal.ofReal (∫ x in B, ‖fderiv ℝ f x‖)) =
      ENNReal.ofReal (16*r*volume.real B*(∫ x in B, ‖fderiv ℝ f x‖)) := by
    simp only [Phys,finrank_euclideanSpace_fin]
    rw [show (2:ℝ≥0∞)^3 = ENNReal.ofReal (8:ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hright,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  simpa only [ProbeHarmonic.norm_fderiv_eq] using hmain

private theorem integral_ball_tendsto {c : Phys} {r : ℝ} {f : ℕ → Phys → ℝ} {g : Phys → ℝ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (ht : Tendsto (fun n => eLpNorm (f n-g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in ball c r, f n x) atTop (𝓝 (∫ x in ball c r, g x)) := by
  let a := (ball c r).indicator (fun _ => (1:ℝ))
  have ha : MemLp a 2 volume := memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _
    (.inr measure_ball_lt_top.ne)
  have he (u : Phys → ℝ) : (∫ x, ⟪u x,a x⟫_ℝ) = ∫ x in ball c r, u x := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases h : x ∈ ball c r <;> simp [a,h]
  simpa only [he] using OneElectronH0.tendsto_integral_inner_of_eLpNorm hf hg ha ht

private theorem integral_pair_error (c : Phys) (r : ℝ) {f g : Phys → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    let B := ball c r
    let ν := volume.restrict B
    (∫ q, |f q.1-f q.2| ∂(ν.prod ν)) ≤
      (∫ q, |g q.1-g q.2| ∂(ν.prod ν)) + 2*volume.real B*(∫ x in B, ‖f x-g x‖) := by
  intro B ν
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have fi : Integrable f ν := (hf.restrict _).integrable (by norm_num)
  have gi : Integrable g ν := (hg.restrict _).integrable (by norm_num)
  let e := fun x => ‖f x-g x‖
  have ei : Integrable e ν := (fi.sub gi).norm
  let Δ := fun (u : Phys → ℝ) (q : Phys × Phys) => |u q.1-u q.2|
  have di (u : Phys → ℝ) (h : Integrable u ν) : Integrable (Δ u) (ν.prod ν) :=
    ((h.comp_fst ν).sub (h.comp_snd ν)).abs
  have he : (∫ q, (Δ f q) ∂(ν.prod ν)) ≤
      ∫ q, (Δ g q + e q.1 + e q.2) ∂(ν.prod ν) := by
    apply integral_mono (di f fi) (((di g gi).add (ei.comp_fst ν)).add (ei.comp_snd ν))
    intro q
    dsimp [Δ,e]
    have h1 := abs_add_le (g q.1-g q.2) (f q.1-g q.1)
    have h2 := abs_sub ((g q.1-g q.2)+(f q.1-g q.1)) (f q.2-g q.2)
    rw [show (g q.1-g q.2+(f q.1-g q.1))-(f q.2-g q.2) = f q.1-f q.2 by ring] at h2
    linarith
  have hdg : Integrable (fun q : Phys × Phys => Δ g q + e q.1) (ν.prod ν) := (di g gi).add (ei.comp_fst ν)
  rw [integral_add hdg (ei.comp_snd ν),
    integral_add (di g gi) (ei.comp_fst ν),integral_prod _ (ei.comp_fst ν),
    integral_prod _ (ei.comp_snd ν)] at he
  simp only [integral_const,smul_eq_mul, integral_const_mul,ν,measureReal_restrict_apply_univ] at he
  dsimp [Δ,e,ν,B] at he ⊢
  linarith

/-- Relative L¹ Poincaré for compactly supported physical H¹ representatives.
Compact support may be obtained by a cutoff equal to one near the ball. -/
theorem ball_pairwise_L1 {c : Phys} {r : ℝ} (hr : 0 ≤ r)
    {z : Phys → ℝ} {Z : Phys → Phys} (hz : IsH1Gradient z Z) (hc : HasCompactSupport z) :
    let B := ball c r
    let ν := volume.restrict B
    (∫ q, |z q.1-z q.2| ∂(ν.prod ν)) ≤ 16*r*volume.real B*(∫ x in B, ‖Z x‖) := by
  intro B ν
  obtain ⟨δ,hδ,hδU⟩ := BoundedCompact.convolution_mem_testFns
    (hz.1.locallyIntegrable (by norm_num)) hc isOpen_univ (subset_univ _)
  let b : ℕ → ContDiffBump (0 : Phys) := fun n =>
    ⟨δ/((n:ℝ)+1)/2, δ/((n:ℝ)+1), by positivity, by
      have : 0 < δ/((n:ℝ)+1) := by positivity
      linarith⟩
  have hb (n : ℕ) : (b n).rOut ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hr' : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ using 1 <;> simp [b,div_eq_mul_inv]
  have hi : ∀ᶠ n in atTop, (b n).rOut ≤ 2*(b n).rIn := .of_forall fun n => by dsimp [b]; linarith
  let η (n : ℕ) := z ⋆[lsmul ℝ ℝ,vol3] (b n).normed vol3
  have ht (n : ℕ) : η n ∈ testFns univ := hδU _ (hb n)
  have hf (n : ℕ) : η n = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] z := by
    apply convolution_symm; ext; simp
  have hg (n : ℕ) : gradient (η n) = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] Z :=
    BoundedCompact.gradient_convolution (hz.1.locallyIntegrable (by norm_num)) (hz.2.1.locallyIntegrable
      (by norm_num)) hz.2.2 (b n).contDiff_normed (b n).hasCompactSupport_normed
  have tG := BoundedCompact.convolution_tendsto_l2 hz.2.1 hr' hi
  have tZ := BoundedCompact.convolution_tendsto_l2 hz.1 hr' hi
  have hgn : Tendsto (fun n => ∫ x in B, ‖gradient (η n) x‖) atTop (𝓝 (∫ x in B, ‖Z x‖)) := by
    apply integral_ball_tendsto (fun n => (ProbeFree.test_gradient_memLp (ht n)).norm) hz.2.1.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tG
      (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
    rw [← hg]
    apply eLpNorm_mono (((ProbeFree.test_gradient_memLp (ht n)).norm.sub hz.2.1.norm).aestronglyMeasurable)
    intro x
    exact abs_norm_sub_norm_le _ _
  have hen : Tendsto (fun n => ∫ x in B, ‖z x-η n x‖) atTop (𝓝 0) := by
    have h := integral_ball_tendsto (c:=c) (r:=r)
      (fun n => (hz.1.sub (ProbeFree.test_memLp (ht n))).norm) (g:=0) (MemLp.zero ..) (by
        convert tZ using 1
        funext n
        rw [← hf]
        rw [sub_zero,eLpNorm_norm _ (hz.1.sub (ProbeFree.test_memLp (ht n))).aestronglyMeasurable, ← neg_sub (η n) z, eLpNorm_neg])
    simpa using h
  have hlim := (hgn.const_mul (16*r*volume.real B)).add (hen.const_mul (2*volume.real B))
  simp only [mul_zero,add_zero] at hlim
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro n
  exact (integral_pair_error c r hz.1 (ProbeFree.test_memLp (ht n))).trans
    (add_le_add_left (ball_pairwise_L1_smooth (c:=c) hr (ht n).1) _)

end ThermalCrystals.Interior
