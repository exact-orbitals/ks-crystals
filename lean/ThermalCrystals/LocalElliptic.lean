import ThermalCrystals.LocalSobolev
import ThermalCrystals.CoulombHardy
import Common.Analysis.LocalH1

/-!
# Local elliptic estimates for the scalar adjoint bootstrap

The compactness lemmas below pass actual L² derivative bounds through smooth
approximations. They introduce no boundary condition or classical input.
-/

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Convolution Laplacian
noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.C2WeakGradient

/-- Strong L² convergence and a uniform weak-gradient bound give a genuine
weak gradient of the limit, with the same bound. -/
theorem weakGradient_of_l2_limit (u : ℕ → Phys → ℝ) (du : ℕ → Phys → Phys)
    {f : Phys → ℝ} (hf : MemLp f 2 volume)
    (hu : ∀ n, MemLp (u n) 2 volume) (hdu : ∀ n, MemLp (du n) 2 volume)
    (hw : ∀ n, HasWeakGradient (u n) (du n))
    (hs : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0))
    {R : ℝ} (hb : ∀ n, ‖(hdu n).toLp (du n)‖ ≤ R) :
    ∃ g : Phys → Phys, ∃ hg : MemLp g 2 volume,
      HasWeakGradient f g ∧ ‖hg.toLp g‖ ≤ R := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨G, σ, hσ, hG⟩ := CoulombSystems.LocalH1.weak_subseq_hilbert
    (fun n => (hdu n).toLp (du n)) R hb
  have hR : 0 ≤ R := (norm_nonneg _).trans (hb 0)
  have hbound : ‖G‖ ≤ R := by
    have ht := (hG G).abs
    have hineq : |⟪G, G⟫_ℝ| ≤ R * ‖G‖ := le_of_tendsto' ht (fun n =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb (σ n)) (norm_nonneg _)))
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hineq
    nlinarith [norm_nonneg G]
  refine ⟨G, Lp.memLp G, ?_, ?_⟩
  · intro φ hφ hφc v
    have hv : MemLp (fun x => φ x • v) 2 volume :=
      (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hφc.smul_right
    have hd : MemLp (fun x => fderiv ℝ φ x v) 2 volume :=
      (CoulombSystems.LocalH1.contDiff_dir hφ v).continuous.memLp_of_hasCompactSupport
        (hφc.fderiv_apply ℝ v)
    let w := hv.toLp (fun x => φ x • v)
    let t := hd.toLp (fun x => fderiv ℝ φ x v)
    have hpG : ∀ (a : Phys → Phys) (ha : MemLp a 2 volume),
        ⟪ha.toLp a, w⟫_ℝ = (∫ x, ⟪a x, v⟫_ℝ * φ x) := by
      intro a ha
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
      rw [h1, h2, inner_smul_right, mul_comm]
    have hpF : ∀ (a : Phys → ℝ) (ha : MemLp a 2 volume),
        ⟪ha.toLp a, t⟫_ℝ = (∫ x, a x * fderiv ℝ φ x v) := by
      intro a ha
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toLp, hd.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp [real_inner_comm, mul_comm]
    have heq (n : ℕ) : ⟪(hu n).toLp (u n), t⟫_ℝ = -⟪(hdu n).toLp (du n), w⟫_ℝ := by
      rw [hpF, hpG]
      exact hw n φ hφ hφc v
    have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).mpr hs
    have hl : Tendsto (fun n => ⟪(hu (σ n)).toLp (u (σ n)), t⟫_ℝ) atTop
        (𝓝 ⟪hf.toLp f, t⟫_ℝ) :=
      (hlp.comp hσ.tendsto_atTop).inner tendsto_const_nhds
    have hr : Tendsto (fun n => ⟪(hu (σ n)).toLp (u (σ n)), t⟫_ℝ) atTop
        (𝓝 (-⟪G, w⟫_ℝ)) := by
      simp_rw [heq]
      exact (hG w).neg
    have he := tendsto_nhds_unique hl hr
    rw [hpF] at he
    have hp : ⟪G, w⟫_ℝ = (∫ x, ⟪G x, v⟫_ℝ * φ x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp] with x h2
      rw [h2, inner_smul_right, mul_comm]
    rwa [hp] at he
  · simpa only [Lp.toLp_coeFn] using hbound


/-- A normalized radial bump is self-adjoint under real integral pairing.
The Fubini step is justified by L¹ integrability and the compact test bound. -/
theorem integral_bump_convolution_mul {f g : Phys → ℝ} (hf : Integrable f volume)
    (hg : Continuous g) (hgc : HasCompactSupport g) (b : ContDiffBump (0 : Phys)) :
    (∫ x, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) x * g x) =
      (∫ x, f x * (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) x) := by
  obtain ⟨M, _, hM⟩ := (hgc.isCompact_range hg).isBounded.exists_pos_norm_lt
  have hbound : ∀ x, ‖g x‖ ≤ M := fun x => (hM (g x) ⟨x, rfl⟩).le
  have hb : Integrable (b.normed volume) (volume : Measure Phys) := b.integrable_normed
  have hbase := hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hb
  have hprod : Integrable (fun p : Phys × Phys =>
      (f p.2 * b.normed volume (p.1 - p.2)) * g p.1) (volume.prod volume) := by
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Function.comp_apply] using
      hbase.mul_bdd (hg.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ (fun p => hbound p.1))
  calc
    _ = ∫ x, ∫ y, f y * b.normed volume (x - y) * g x := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, integral_mul_const])
    _ = ∫ y, ∫ x, f y * b.normed volume (x - y) * g x := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ (fun y => ?_)
      change (∫ x, f y * b.normed volume (x - y) * g x) =
        f y * (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) y
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ (fun x => ?_)
      change f y * b.normed volume (x - y) * g x = f y * (g x * b.normed volume (y - x))
      have he : b.normed volume (x - y) = b.normed volume (y - x) := by
        simpa only [neg_sub] using b.normed_neg (μ := volume) (y - x)
      rw [he]
      ring


/-- The ordinary Laplacian of a compact smooth function is its distributional
Laplacian. No elliptic regularity input is used. -/
theorem classical_dist_laplacian {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) : CoulombSystems.IsDistLaplacian u (Δ u) := by
  have hΔ : Continuous (Δ u) := by
    rw [funext (CoulombSystems.LocalH1.laplacian_eq_sum_dir (hu.of_le (by simp)))]
    exact continuous_finsetSum _ (fun i _ =>
      (CoulombSystems.LocalH1.contDiff_dir (CoulombSystems.LocalH1.contDiff_dir hu _) _).continuous)
  refine ⟨hu.continuous.locallyIntegrable, hΔ.locallyIntegrable, ?_⟩
  intro φ hφ
  have h1 := CoulombSystems.LocalH1.integral_inner_gradient_eq hu hφ.1 hφ.2.1
  have h2 := CoulombSystems.LocalH1.integral_inner_gradient_eq hφ.1 hu huc
  have hs : (∫ x, ⟪gradient u x, gradient φ x⟫_ℝ) =
      (∫ x, ⟪gradient φ x, gradient u x⟫_ℝ) :=
    integral_congr_ae (ae_of_all _ (fun x => real_inner_comm _ _))
  have hm : (∫ x, Δ φ x * u x) = (∫ x, u x * Δ φ x) :=
    integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
  rw [hs] at h1
  rw [hm] at h2
  linarith


/-- A compact smooth scalar has a compact smooth ordinary Laplacian. -/
theorem laplacian_test {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ContDiff ℝ ∞ (Δ u) ∧ HasCompactSupport (Δ u) := by
  have he := funext (CoulombSystems.LocalH1.laplacian_eq_sum_dir (hu.of_le (by simp)))
  rw [he]
  constructor
  · exact ContDiff.sum (fun i _ =>
      CoulombSystems.LocalH1.contDiff_dir (CoulombSystems.LocalH1.contDiff_dir hu _) _)
  · have hh : HasCompactSupport (∑ i : Fin 3, fun x =>
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ i)) x
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
      HasCompactSupport.finset_sum (fun i _ =>
        (hc.fderiv_apply ℝ _).fderiv_apply ℝ _)
    convert hh using 1
    funext x
    simp only [Finset.sum_apply]

/-- Testing a distribution with its twice-mollified value gives the gradient
energy of the once-mollified value. This identity does not assume a weak
gradient for the original function. -/
theorem mollified_energy_identity {f : Phys → ℝ} (hf : Integrable f volume)
    (hfc : HasCompactSupport f) (b : ContDiffBump (0 : Phys)) :
    let u := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume
    (∫ x, f x * Δ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) x) =
      -(∫ x, ‖gradient u x‖ ^ 2) := by
  let u := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume
  have hu : ContDiff ℝ ∞ u :=
    b.hasCompactSupport_normed.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hf.locallyIntegrable b.contDiff_normed
  have huc : HasCompactSupport u := hfc.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    b.hasCompactSupport_normed
  have hdist := classical_dist_laplacian hu huc
  have hΔ : Δ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) =
      ((Δ u) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) :=
    funext (fun x => CoulombSystems.LocalH1.laplacian_conv hdist b.contDiff_normed
      b.hasCompactSupport_normed x)
  have hp := integral_bump_convolution_mul hf (laplacian_test hu huc).1.continuous
    (laplacian_test hu huc).2 b
  change (∫ x, f x * Δ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) x) = _
  rw [hΔ, ← hp]
  have hi := CoulombSystems.LocalH1.integral_inner_gradient_eq hu hu huc
  simp only [real_inner_self_eq_norm_sq] at hi
  have hs : (∫ x, u x * Δ u x) = (∫ x, Δ u x * u x) :=
    integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
  change (∫ x, u x * Δ u x) = _
  rw [hs]
  linarith


/-- Squared-norm integral estimates transfer to genuine L² quotient norms. -/
theorem l2Norm_mono {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : Phys → E} {g : Phys → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : (∫ x, ‖f x‖ ^ 2) ≤ (∫ x, ‖g x‖ ^ 2)) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ := by
  rw [CoulombSystems.ProbeFree.integral_norm_sq_eq_norm_toLp hf,
    CoulombSystems.ProbeFree.integral_norm_sq_eq_norm_toLp hg] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The actual L² norm of a scalar mollification is bounded by the original norm. -/
theorem bump_right_l2_bound {f : Phys → ℝ} (hf : MemLp f 2 volume)
    (b : ContDiffBump (0 : Phys)) :
    ∃ hu : MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume) 2 volume,
      ‖hu.toLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume)‖ ≤ ‖hf.toLp f‖ := by
  have hh := CoulombSystems.BoundedCompact.integral_norm_convolution_sq_le hf b
  rw [CoulombSystems.LocalH1.conv_swap b f] at hh
  exact ⟨hh.1, l2Norm_mono hh.1 hf hh.2⟩


/-- A distributional H⁻¹ bound controls the gradients of every mollification.
The original function is only L² with compact support; its gradient is not
assumed. This is the energy step of the first elliptic gain. -/
theorem mollified_gradient_bound {f : Phys → ℝ} (hf : MemLp f 2 volume)
    (hfc : HasCompactSupport f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ φ : Phys → ℝ, ∀ hφ : φ ∈ CoulombSystems.testFns Set.univ,
      |(∫ x, f x * Δ φ x)| ≤ A * ‖(CoulombSystems.ProbeFree.test_memLp hφ).toLp φ‖ +
        B * ‖(gradient_test_memLp hφ.1 hφ.2.1).toLp (gradient φ)‖)
    (b : ContDiffBump (0 : Phys)) :
    ∃ hd : MemLp (gradient (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume)) 2 volume,
      ‖hd.toLp (gradient (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume))‖ ≤
        A + B + ‖hf.toLp f‖ := by
  let u := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume
  let ψ := u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b.normed volume
  have hu : ContDiff ℝ ∞ u :=
    b.hasCompactSupport_normed.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (hf.locallyIntegrable (by norm_num)) b.contDiff_normed
  have huc : HasCompactSupport u := hfc.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    b.hasCompactSupport_normed
  have hψ : ψ ∈ CoulombSystems.testFns Set.univ := ⟨
    b.hasCompactSupport_normed.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hu.continuous.locallyIntegrable b.contDiff_normed,
    huc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) b.hasCompactSupport_normed, subset_univ _⟩
  have hdu := gradient_test_memLp hu huc
  obtain ⟨hum, hub⟩ := bump_right_l2_bound hf b
  obtain ⟨hψm, hψb⟩ := bump_right_l2_bound hum b
  have hψnorm : ‖(CoulombSystems.ProbeFree.test_memLp hψ).toLp ψ‖ ≤ ‖hf.toLp f‖ :=
    hψb.trans hub
  have hg : gradient ψ = b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient u :=
    CoulombSystems.BoundedCompact.gradient_convolution hu.continuous.locallyIntegrable
      (hdu.locallyIntegrable (by norm_num)) (classical_hasWeakGradient hu)
      b.contDiff_normed b.hasCompactSupport_normed
  have hgrad := CoulombSystems.BoundedCompact.integral_norm_convolution_sq_le hdu b
  rw [← hg] at hgrad
  have hgNorm : ‖(gradient_test_memLp hψ.1 hψ.2.1).toLp (gradient ψ)‖ ≤
      ‖hdu.toLp (gradient u)‖ := l2Norm_mono _ hdu hgrad.2
  have hfi : Integrable f volume :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
      ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact hfc)
  have he := mollified_energy_identity hfi hfc b
  change (∫ x, f x * Δ ψ x) = -(∫ x, ‖gradient u x‖ ^ 2) at he
  have hh := hbound ψ hψ
  rw [he, abs_neg, abs_of_nonneg (integral_nonneg (fun x => sq_nonneg _))] at hh
  have hsq : ‖hdu.toLp (gradient u)‖ ^ 2 ≤
      A * ‖hf.toLp f‖ + B * ‖hdu.toLp (gradient u)‖ := by
    rw [← CoulombSystems.ProbeFree.integral_norm_sq_eq_norm_toLp hdu]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hψnorm hA)
      (mul_le_mul_of_nonneg_left hgNorm hB))
  refine ⟨hdu, ?_⟩
  change ‖hdu.toLp (gradient u)‖ ≤ _
  by_contra hn
  have ht : A + B + ‖hf.toLp f‖ < ‖hdu.toLp (gradient u)‖ := lt_of_not_ge hn
  have hxp : 0 < ‖hdu.toLp (gradient u)‖ + A + ‖hf.toLp f‖ := by
    have := norm_nonneg (hf.toLp f)
    linarith
  have hp := mul_pos (sub_pos.mpr ht) hxp
  nlinarith [norm_nonneg (hf.toLp f), sq_nonneg A, sq_nonneg ‖hf.toLp f‖,
    mul_nonneg hA (norm_nonneg (hf.toLp f)), mul_nonneg hB hA,
    mul_nonneg hB (norm_nonneg (hf.toLp f))]


/-- First elliptic gain: a compactly supported L² distribution whose
Laplacian is bounded on H¹ tests is itself in H¹, quantitatively. -/
theorem h1_of_distribution_bound {f : Phys → ℝ} (hf : MemLp f 2 volume)
    (hfc : HasCompactSupport f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ φ : Phys → ℝ, ∀ hφ : φ ∈ CoulombSystems.testFns Set.univ,
      |(∫ x, f x * Δ φ x)| ≤ A * ‖(CoulombSystems.ProbeFree.test_memLp hφ).toLp φ‖ +
        B * ‖(gradient_test_memLp hφ.1 hφ.2.1).toLp (gradient φ)‖) :
    ∃ g : Phys → Phys, ∃ hg : MemLp g 2 volume,
      HasWeakGradient f g ∧ ‖hg.toLp g‖ ≤ A + B + ‖hf.toLp f‖ := by
  obtain ⟨b, hr, hbr⟩ := CoulombSystems.exists_bump_seq
  let u : ℕ → Phys → ℝ := fun n => f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (b n).normed volume
  have hu : ∀ n, MemLp (u n) 2 volume := fun n => (bump_right_l2_bound hf (b n)).choose
  have hd : ∀ n, MemLp (gradient (u n)) 2 volume := fun n =>
    (mollified_gradient_bound hf hfc hA hB hbound (b n)).choose
  have hb : ∀ n, ‖(hd n).toLp (gradient (u n))‖ ≤ A + B + ‖hf.toLp f‖ := fun n =>
    (mollified_gradient_bound hf hfc hA hB hbound (b n)).choose_spec
  have hw : ∀ n, HasWeakGradient (u n) (gradient (u n)) := fun n =>
    classical_hasWeakGradient ((b n).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (hf.locallyIntegrable (by norm_num)) (b n).contDiff_normed)
  have hs : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0) := by
    have hh := CoulombSystems.BoundedCompact.convolution_tendsto_l2 hf hr (Eventually.of_forall hbr)
    simpa only [CoulombSystems.LocalH1.conv_swap] using hh
  exact weakGradient_of_l2_limit u (fun n => gradient (u n)) hf hu hd hw hs hb


/-- Commutation of smooth directional derivatives, from the proved symmetry
of the second Fréchet derivative. -/
theorem second_partials_commute {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u)
    (v w x : Phys) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w =
      fderiv ℝ (fun y => fderiv ℝ u y w) x v := by
  rw [CoulombSystems.LocalH1.fderiv_fderiv_apply (hu.of_le (by simp)),
    CoulombSystems.LocalH1.fderiv_fderiv_apply (hu.of_le (by simp))]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w v

/-- The ordinary Laplacian commutes with a smooth directional derivative. -/
theorem partial_laplacian_commute {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u)
    (v x : Phys) :
    fderiv ℝ (Δ u) x v = Δ (fun y => fderiv ℝ u y v) x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : Δ u = fun y => ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i) :=
    funext (CoulombSystems.LocalH1.laplacian_eq_sum_dir (hu.of_le (by simp)))
  have hd : HasFDerivAt
      (fun y => ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i))
      (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i)) x) x := by
    exact HasFDerivAt.fun_sum (fun i _ =>
      ((CoulombSystems.LocalH1.contDiff_dir (CoulombSystems.LocalH1.contDiff_dir hu _) _).differentiable
        (by simp) x).hasFDerivAt)
  rw [he, hd.fderiv]
  simp only [ContinuousLinearMap.sum_apply]
  rw [CoulombSystems.LocalH1.laplacian_eq_sum_dir
    ((CoulombSystems.LocalH1.contDiff_dir hu v).of_le (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  have hc := second_partials_commute (CoulombSystems.LocalH1.contDiff_dir hu (e i)) (e i) v x
  have hh : (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y v) =
      (fun y => fderiv ℝ (fun z => fderiv ℝ u z v) y (e i)) :=
    funext (fun y => second_partials_commute hu (e i) v y)
  rw [hc, hh]


/-- Each coordinate of an L² vector field is square integrable. -/
theorem coordinate_memLp {g : Phys → Phys} (hg : MemLp g 2 volume) (i : Fin 3) :
    MemLp (fun x => g x i) 2 volume :=
  hg.of_le ((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable) (ae_of_all _ (fun x => PiLp.norm_apply_le (g x) i))

/-- Coordinate extraction contracts the actual L² norm. -/
theorem coordinate_norm_le {g : Phys → Phys} (hg : MemLp g 2 volume) (i : Fin 3) :
    ‖(coordinate_memLp hg i).toLp (fun x => g x i)‖ ≤ ‖hg.toLp g‖ := by
  apply l2Norm_mono
  apply integral_mono
    ((coordinate_memLp hg i).norm.integrable_sq) (hg.norm.integrable_sq)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (g x) i) 2

/-- A whole-space weak gradient supplies each of the shared local partials. -/
theorem weakPartialOn_univ_of_gradient {f : Phys → ℝ} {g : Phys → Phys}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient f g) (i : Fin 3) :
    HasWeakPartialOn f (fun x => g x i) Set.univ i := by
  refine ⟨by simpa using hf, by simpa using coordinate_memLp hg i, ?_⟩
  intro φ hφ hcs _
  have hh := hw φ hφ hcs (EuclideanSpace.basisFun (Fin 3) ℝ i)
  simpa only [EuclideanSpace.inner_basisFun_real, smul_eq_mul, mul_comm] using hh


/-- When Δf is L², the distributional Laplacian of every weak first derivative
has an H⁻¹ test bound with the L² norm of Δf. -/
theorem gradient_component_laplacian_bound {f q : Phys → ℝ} {g : Phys → Phys}
    (hq : MemLp q 2 volume) (hw : HasWeakGradient f g)
    (hdist : CoulombSystems.IsDistLaplacian f q) (i : Fin 3)
    (φ : Phys → ℝ) (hφ : φ ∈ CoulombSystems.testFns Set.univ) :
    |(∫ x, g x i * Δ φ x)| ≤
      ‖hq.toLp q‖ * ‖(gradient_test_memLp hφ.1 hφ.2.1).toLp (gradient φ)‖ := by
  let v := EuclideanSpace.basisFun (Fin 3) ℝ i
  let ψ : Phys → ℝ := fun x => fderiv ℝ φ x v
  have hψ : ψ ∈ CoulombSystems.testFns Set.univ :=
    ⟨CoulombSystems.LocalH1.contDiff_dir hφ.1 v, hφ.2.1.fderiv_apply ℝ v, subset_univ _⟩
  have hh := hw (Δ φ) (laplacian_test hφ.1 hφ.2.1).1 (laplacian_test hφ.1 hφ.2.1).2 v
  simp only [v, EuclideanSpace.inner_basisFun_real] at hh
  simp_rw [partial_laplacian_commute hφ.1] at hh
  have hqeq := hdist.2.2 ψ hψ
  change (∫ x, f x * Δ ψ x) = -(∫ x, g x i * Δ φ x) at hh
  rw [hqeq] at hh
  have he : (∫ x, g x i * Δ φ x) = -(∫ x, q x * ψ x) := by linarith
  rw [he, abs_neg]
  have heψ : ψ = (fun x => gradient φ x i) := by
    funext x
    dsimp [ψ, v]
    rw [← inner_gradient_left, EuclideanSpace.inner_basisFun_real]
  rw [heψ]
  have hgφ := gradient_test_memLp hφ.1 hφ.2.1
  exact (abs_integral_mul_le_l2 hq (coordinate_memLp hgφ i)).trans
    (mul_le_mul_of_nonneg_left (coordinate_norm_le hgφ i) (norm_nonneg _))


/-- Second elliptic gain for a localization with an explicitly compactly
supported weak gradient. Each gradient component uses the proved first gain;
no boundary condition or independent regularity theorem is assumed. -/
theorem compact_h2_of_laplacian {f q : Phys → ℝ} {g : Phys → Phys}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient f g)
    (hgc : HasCompactSupport g) (hq : MemLp q 2 volume)
    (hdist : CoulombSystems.IsDistLaplacian f q) :
    ∃ d : H2Data f Set.univ,
      d.norm ≤ ‖hf.toLp f‖ + 12 * ‖hg.toLp g‖ + 9 * ‖hq.toLp q‖ := by
  have hrows : ∀ i : Fin 3, ∃ H : Phys → Phys, ∃ hH : MemLp H 2 volume,
      HasWeakGradient (fun x => g x i) H ∧
        ‖hH.toLp H‖ ≤ ‖hq.toLp q‖ + ‖(coordinate_memLp hg i).toLp (fun x => g x i)‖ := by
    intro i
    have hc : HasCompactSupport (fun x => g x i) :=
      hgc.comp_left (g := fun y : Phys => y i) (by simp)
    have hb : ∀ φ : Phys → ℝ, ∀ hφ : φ ∈ CoulombSystems.testFns Set.univ,
        |(∫ x, g x i * Δ φ x)| ≤
          0 * ‖(CoulombSystems.ProbeFree.test_memLp hφ).toLp φ‖ +
            ‖hq.toLp q‖ * ‖(gradient_test_memLp hφ.1 hφ.2.1).toLp (gradient φ)‖ := by
      intro φ hφ
      simpa only [zero_mul, zero_add] using gradient_component_laplacian_bound hq hw hdist i φ hφ
    simpa only [zero_add] using h1_of_distribution_bound (coordinate_memLp hg i) hc
      (A := 0) (B := ‖hq.toLp q‖) (by norm_num) (norm_nonneg _) hb
  choose H hHm hHw hHb using hrows
  let d : H2Data f Set.univ := {
    isOpen := isOpen_univ
    first := fun i x => g x i
    second := fun i j x => H i x j
    memL2 := by simpa only [Measure.restrict_univ] using hf
    firstL2 := fun i => by simpa only [Measure.restrict_univ] using coordinate_memLp hg i
    secondL2 := fun i j => by simpa only [Measure.restrict_univ] using coordinate_memLp (hHm i) j
    weak_first := weakPartialOn_univ_of_gradient hf hg hw
    weak_second := fun i => weakPartialOn_univ_of_gradient (coordinate_memLp hg i) (hHm i) (hHw i) }
  have he : d.norm = ‖hf.toLp f‖ +
      (∑ i, ‖(coordinate_memLp hg i).toLp (fun x => g x i)‖) +
      (∑ i, ∑ j, ‖(coordinate_memLp (hHm i) j).toLp (fun x => H i x j)‖) := by
    simp only [H2Data.norm, d, Lp.norm_toLp, Measure.restrict_univ]
  have hb (i j : Fin 3) : ‖(coordinate_memLp (hHm i) j).toLp (fun x => H i x j)‖ ≤
      ‖hq.toLp q‖ + ‖hg.toLp g‖ :=
    (coordinate_norm_le (hHm i) j).trans ((hHb i).trans
      (add_le_add le_rfl (coordinate_norm_le hg i)))
  refine ⟨d, ?_⟩
  calc
    d.norm = _ := he
    _ ≤ ‖hf.toLp f‖ + (∑ _i : Fin 3, ‖hg.toLp g‖) +
        (∑ _i : Fin 3, ∑ _j : Fin 3, (‖hq.toLp q‖ + ‖hg.toLp g‖)) := by
      exact add_le_add
        (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => coordinate_norm_le hg i)))
        (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


/-- A pointwise norm bound by an L² function gives membership and a bound on
the genuine L² norm, allowing different target Hilbert spaces. -/
theorem l2_norm_bound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : Phys → E} {g : Phys → F} (hf : MemLp f 2 volume)
    (hgm : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ‖g x‖ ≤ M * ‖f x‖) :
    ∃ hg : MemLp g 2 volume, ‖hg.toLp g‖ ≤ M * ‖hf.toLp f‖ := by
  have hcf : MemLp (M • f) 2 volume := hf.const_smul M
  have hp : ∀ x, ‖g x‖ ≤ ‖(M • f) x‖ := by
    intro x
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM] using hb x
  have hg : MemLp g 2 volume := hcf.of_le hgm (ae_of_all _ hp)
  refine ⟨hg, ?_⟩
  have hn : ‖hg.toLp g‖ ≤ ‖hcf.toLp (M • f)‖ := by
    apply l2Norm_mono
    exact integral_mono (hg.norm.integrable_sq) (hcf.norm.integrable_sq)
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hp x) 2)
  refine hn.trans_eq ?_
  rw [MemLp.toLp_const_smul, norm_smul, Real.norm_of_nonneg hM]

/-- Triangle inequality with actual L² function witnesses. -/
theorem l2Norm_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : Phys → E} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖(hf.add hg).toLp (f + g)‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := by
  rw [MemLp.toLp_add]
  exact norm_add_le _ _

end ThermalCrystals.AdjointCoulomb
