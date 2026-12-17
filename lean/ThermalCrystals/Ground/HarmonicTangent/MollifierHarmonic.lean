import ThermalCrystals.Ground.HarmonicTangent.RadialFlux

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Set Metric InnerProductSpace Filter
open scoped ContDiff Topology Laplacian

private def mollifierAffine (c : Space) (t : ℝ) (x : Space) := c + t • x

private lemma mollifierAffine_hasFDerivAt (c : Space) (t : ℝ) (x : Space) :
    HasFDerivAt (mollifierAffine c t) (t • ContinuousLinearMap.id ℝ Space) x :=
  ((hasFDerivAt_id x).const_smul t).const_add c

private lemma mollifier_eval_hessian {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (c v : Space) (t : ℝ) :
    let g := fun x => fderiv ℝ u (mollifierAffine c t x) v
    ContDiff ℝ 1 g ∧ ∀ x, fderiv ℝ g x v =
      t * iteratedFDeriv ℝ 2 u (mollifierAffine c t x) ![v,v] := by
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  have df : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have af : ContDiff ℝ 1 (mollifierAffine c t) := by unfold mollifierAffine; fun_prop
  refine ⟨ev.contDiff.comp (df.comp af),fun x => ?_⟩
  have h := ev.hasFDerivAt.comp x (((df.differentiable_one (mollifierAffine c t x)).hasFDerivAt).comp x
    (mollifierAffine_hasFDerivAt c t x))
  rw [show fderiv ℝ (fun x => fderiv ℝ u (mollifierAffine c t x) v) x =
    ev.comp ((fderiv ℝ (fderiv ℝ u) (mollifierAffine c t x)).comp (t • ContinuousLinearMap.id ℝ Space)) from h.fderiv]
  simp [ev,iteratedFDeriv_two_apply,smul_eq_mul]

lemma mollifier_weighted_flux {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) (θ : Mollifier) (c : Space) (t : ℝ) :
    (∫ x, θ.profile x * fderiv ℝ u (c+t • x) x) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let g (i : Fin 3) (x : Space) := fderiv ℝ u (mollifierAffine c t x) (e i)
  let A (i : Fin 3) (x : Space) := radialFlux θ x * fderiv ℝ (g i) x (e i)
  let B (i : Fin 3) (x : Space) := fderiv ℝ (radialFlux θ) x (e i) * g i x
  have fd : Differentiable ℝ (radialFlux θ) := fun x => (radialFlux_smooth θ).differentiable (by simp) x
  have g1 (i) : ContDiff ℝ 1 (g i) := (mollifier_eval_hessian hu c (e i) t).1
  have g2 (i x) := (mollifier_eval_hessian hu c (e i) t).2 x
  have ai (i) : Integrable (A i) := (fd.continuous.mul
    (((g1 i).continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
    (radialFlux_compact θ).mul_right
  have bi (i) : Integrable (B i) := by
    have eqn : B i = fun x => -2 * θ.profile x * inner ℝ x (e i) * g i x := by
      funext x; dsimp only [B]; rw [radialFlux_fderiv]
    rw [eqn]
    exact (((continuous_const.mul θ.smooth.continuous).mul (continuous_id.inner continuous_const)).mul
      (g1 i).continuous).integrable_of_hasCompactSupport ((θ.compact.mul_left.mul_right).mul_right)
  have byparts (i) : (∫ x, A i x) = -∫ x, B i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (bi i) (ai i)
      ((fd.continuous.mul (g1 i).continuous).integrable_of_hasCompactSupport (radialFlux_compact θ).mul_right)
      (fun x _ => fd x) (fun x _ => (g1 i).differentiable_one x)
  have asum (x : Space) : ∑ i, A i x = 0 := by
    simp only [A]; rw [← Finset.mul_sum]
    simp_rw [show ∀ i, fderiv ℝ (g i) x (e i) =
      t * iteratedFDeriv ℝ 2 u (mollifierAffine c t x) ![e i,e i] from fun i => g2 i x]
    rw [← Finset.mul_sum,← congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u e) _,
      hl,mul_zero,mul_zero]
  have bsum (x : Space) : ∑ i, B i x = -2 * (θ.profile x * fderiv ℝ u (c+t • x) x) := by
    have repr := congrArg (fderiv ℝ u (c+t • x)) (e.sum_repr' x)
    simp only [map_sum,map_smul,smul_eq_mul] at repr
    simp only [B,g,mollifierAffine,radialFlux_fderiv]
    calc _ = (-2 * θ.profile x) * (∑ i, inner ℝ (e i) x * fderiv ℝ u (c+t • x) (e i)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl
              intro i _; rw [real_inner_comm x (e i)]; ring
         _ = _ := by rw [repr]; ring
  have H : (∫ x, ∑ i, A i x) = -∫ x, ∑ i, B i x := by
    rw [integral_finsetSum _ (fun i _ => ai i),integral_finsetSum _ (fun i _ => bi i)]
    simp_rw [byparts,Finset.sum_neg_distrib]
  simp_rw [asum,bsum] at H
  rw [integral_zero,integral_const_mul] at H
  linarith

lemma mollifier_reproduction {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) (θ : Mollifier) (c : Space) (r : ℝ) :
    (∫ x, θ.profile x * u (c + r • x)) = (∫ x, θ.profile x) * u c := by
  let F (t : ℝ) (x : Space) := θ.profile x * u (c+t • x)
  let D (t : ℝ) (x : Space) := θ.profile x * fderiv ℝ u (c+t • x) x
  have uc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by decide)
  have df : Continuous (Function.uncurry D) := by
    exact (θ.smooth.continuous.comp continuous_snd).mul
      ((uc.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd)
  have fc (s : ℝ) : Continuous (F s) :=
    θ.smooth.continuous.mul (hu.continuous.comp (continuous_const.add (continuous_const_smul s)))
  have ht (t : ℝ) : HasDerivAt (fun s => ∫ x, F s x) 0 t := by
    let I := Icc (t-1) (t+1)
    let S := tsupport θ.profile
    have sc : IsCompact S := θ.compact
    have hcap := (isCompact_Icc (α := ℝ) (a := t-1) (b := t+1)).prod sc
    obtain ⟨M,hM⟩ := hcap.exists_bound_of_continuousOn df.continuousOn
    have bound : Integrable (S.indicator (fun _ => M)) :=
      (integrableOn_const sc.measure_lt_top.ne).integrable_indicator sc.measurableSet
    have der (s : ℝ) (x : Space) : HasDerivAt (fun b => F b x) (D s x) s := by
      have lin : HasDerivAt (fun b : ℝ => c+b • x) x s := by
        simpa only [id_eq,one_smul] using (((hasDerivAt_id s).smul_const x).const_add c)
      exact (((hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s lin).const_mul (θ.profile x))
    have hi : Integrable (F t) := (fc t).integrable_of_hasCompactSupport θ.compact.mul_right
    have hb (x : Space) (s : ℝ) (hs : s ∈ I) : ‖D s x‖ ≤ S.indicator (fun _ => M) x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; exact hM (s,x) ⟨hs,hx⟩
      · have hz : θ.profile x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [D,hz,indicator_of_notMem hx]
    have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
      (.of_forall (fun s => (fc s).aestronglyMeasurable)) hi
      ((df.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (μ := volume))
      (ae_of_all _ hb) bound (ae_of_all _ (fun x s _ => der s x))
    exact H.2.congr_deriv (mollifier_weighted_flux hu hl θ c t)
  have h := is_const_of_deriv_eq_zero (fun t => (ht t).differentiableAt) (fun t => (ht t).deriv) r 0
  simpa only [F,zero_smul,add_zero,integral_mul_const] using h

lemma mollifier_reproduction_complex {u : Space → ℂ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) (θ : Mollifier) (c : Space) (r : ℝ) :
    (∫ x, θ.profile x • u (c + r • x)) = u c := by
  have hre : HarmonicOnNhd (fun x => (u x).re) Set.univ := by
    intro x _
    exact (show HarmonicAt u x from ⟨hu.contDiffAt, Filter.Eventually.of_forall hl⟩).comp_CLM Complex.reCLM
  have him : HarmonicOnNhd (fun x => (u x).im) Set.univ := by
    intro x _
    exact (show HarmonicAt u x from ⟨hu.contDiffAt, Filter.Eventually.of_forall hl⟩).comp_CLM Complex.imCLM
  have hre' := mollifier_reproduction (contDiff_iff_contDiffAt.mpr fun x => (hre x trivial).1)
    (fun x => (hre x trivial).2.self_of_nhds) θ c r
  have him' := mollifier_reproduction (contDiff_iff_contDiffAt.mpr fun x => (him x trivial).1)
    (fun x => (him x trivial).2.self_of_nhds) θ c r
  rw [θ.mass, one_mul] at hre' him'
  have hi : Integrable (fun x => θ.profile x • u (c + r • x)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact θ.smooth.continuous.smul (hu.continuous.comp
        (continuous_const.add (continuous_const_smul r)))
    · exact θ.compact.smul_right
  apply Complex.ext
  · change RCLike.re (∫ x, θ.profile x • u (c + r • x)) = RCLike.re (u c)
    rw [← integral_re hi]
    simpa [smul_eq_mul] using hre'
  · change RCLike.im (∫ x, θ.profile x • u (c + r • x)) = RCLike.im (u c)
    rw [← integral_im hi]
    simpa [smul_eq_mul] using him'

end ThermalCrystals.Ground.HarmonicTangent
