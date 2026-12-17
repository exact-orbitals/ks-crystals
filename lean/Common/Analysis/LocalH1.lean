import Common.Analysis.Defs
import Common.Analysis.WeakGradConst
import Common.Analysis.ProbeFree

/-! # Shared analysis lemmas: LocalH1

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff InnerProductSpace Laplacian

noncomputable section
namespace CoulombSystems.LocalH1
open RealAnalysis.C2WeakGradient RealAnalysis.H1

local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem contDiff_dir {h : R3 → ℝ} (hh : ContDiff ℝ ∞ h) (w : R3) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ h y w) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_fderiv_apply {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (x v w : R3) :
    fderiv ℝ (fun y => fderiv ℝ h y w) x v = fderiv ℝ (fderiv ℝ h) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem laplacian_eq_sum_dir {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (x : R3) :
    Δ h x = ∑ i, fderiv ℝ (fun y => fderiv ℝ h y (eb i)) x (eb i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h eb]
  simp [iteratedFDeriv_two_apply, fderiv_fderiv_apply hh]

theorem inner_gradient_eq_sum (f u : R3 → ℝ) (x : R3) :
    ⟪gradient f x, gradient u x⟫_ℝ = ∑ i, fderiv ℝ f x (eb i) * fderiv ℝ u x (eb i) := by
  rw [← (eb).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradient_left, real_inner_comm, inner_gradient_left]

theorem integrable_of_cont_cs {u : R3 → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable u vol3 := hu.integrable_of_hasCompactSupport hc

/-- Integration by parts for the Laplacian against a compactly supported smooth function. -/
theorem integral_inner_gradient_eq {f u : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) :
    ∫ x, ⟪gradient f x, gradient u x⟫_ℝ = -∫ x, Δ f x * u x := by
  have hint1 : ∀ i, Integrable (fun x => fderiv ℝ f x (eb i) * fderiv ℝ u x (eb i)) vol3 := by
    intro i
    refine integrable_of_cont_cs ((contDiff_dir hf _).continuous.mul
      (contDiff_dir hu _).continuous) ?_
    exact (huc.fderiv_apply ℝ (eb i)).mul_left
  have hint2 : ∀ i, Integrable (fun x =>
      fderiv ℝ (fun y => fderiv ℝ f y (eb i)) x (eb i) * u x) vol3 := by
    intro i
    exact integrable_of_cont_cs ((contDiff_dir (contDiff_dir hf _) _).continuous.mul
      hu.continuous) huc.mul_left
  simp_rw [inner_gradient_eq_sum]
  rw [integral_finsetSum _ fun i _ => hint1 i]
  simp_rw [laplacian_eq_sum_dir (hf.of_le (by simp)), Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hint2 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := classical_hasWeakGradient (contDiff_dir hf (eb i)) u hu huc (eb i)
  simpa only [inner_gradient_left] using h


theorem continuous_gradient {h : R3 → ℝ} (hh : ContDiff ℝ ∞ h) : Continuous (gradient h) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hh.continuous_fderiv (by simp))

theorem hasCompactSupport_gradient {h : R3 → ℝ} (hc : HasCompactSupport h) :
    HasCompactSupport (gradient h) :=
  (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)


section Conv
open ContinuousLinearMap
open scoped Convolution

theorem fderiv_conv_apply {f : R3 → ℝ} (hf : LocallyIntegrable f vol3) {η : R3 → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (x v : R3) :
    fderiv ℝ (f ⋆[lsmul ℝ ℝ, vol3] η) x v =
      (f ⋆[lsmul ℝ ℝ, vol3] (fun y => fderiv ℝ η y v)) x := by
  have hd := hηc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf (hη.of_le (by simp)) x
  rw [hd.fderiv, convolution_precompR_apply (lsmul ℝ ℝ) hf (hηc.fderiv ℝ)
    (hη.continuous_fderiv (by simp))]

theorem fderiv_fderiv_conv_apply {f : R3 → ℝ} (hf : LocallyIntegrable f vol3) {η : R3 → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (x v w : R3) :
    fderiv ℝ (fun y => fderiv ℝ (f ⋆[lsmul ℝ ℝ, vol3] η) y w) x v =
      (f ⋆[lsmul ℝ ℝ, vol3] (fun y => fderiv ℝ (fun z => fderiv ℝ η z w) y v)) x := by
  have he : (fun y => fderiv ℝ (f ⋆[lsmul ℝ ℝ, vol3] η) y w) =
      (f ⋆[lsmul ℝ ℝ, vol3] (fun y => fderiv ℝ η y w)) :=
    funext fun y => fderiv_conv_apply hf hη hηc y w
  rw [he, fderiv_conv_apply hf (contDiff_dir hη w) (hηc.fderiv_apply ℝ w)]

theorem fderiv_reflect {h : R3 → ℝ} (hh : Differentiable ℝ h) (x t w : R3) :
    fderiv ℝ (fun s => h (x - s)) t w = -fderiv ℝ h (x - t) w := by
  have hc := (hh (x - t)).hasFDerivAt.comp t ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  change HasFDerivAt (fun s : R3 => h (x - s)) _ t at hc
  rw [hc.fderiv]
  simp

theorem laplacian_reflect {η : R3 → ℝ} (hη : ContDiff ℝ ∞ η) (x t : R3) :
    Δ (fun s => η (x - s)) t = ∑ i, fderiv ℝ (fun z => fderiv ℝ η z (eb i)) (x - t) (eb i) := by
  have hψ : ContDiff ℝ ∞ (fun s => η (x - s)) := hη.comp (contDiff_const.sub contDiff_id)
  rw [laplacian_eq_sum_dir (hψ.of_le (by simp))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun s => fderiv ℝ (fun s => η (x - s)) s (eb i)) =
      fun s => -(fun z => fderiv ℝ η z (eb i)) (x - s) :=
    funext fun s => fderiv_reflect (hη.differentiable (by simp)) x s (eb i)
  rw [h1, fderiv_fun_neg, neg_apply,
    fderiv_reflect ((contDiff_dir hη _).differentiable (by simp)), neg_neg]

/-- The Laplacian of the mollification `f ⋆ η` is `g ⋆ η` when `Δf = g` distributionally. -/
theorem laplacian_conv {f g : R3 → ℝ} (hfg : IsDistLaplacian f g) {η : R3 → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (x : R3) :
    Δ (f ⋆[lsmul ℝ ℝ, vol3] η) x = (g ⋆[lsmul ℝ ℝ, vol3] η) x := by
  obtain ⟨hf, hg, hΔ⟩ := hfg
  have hF : ContDiff ℝ ∞ (f ⋆[lsmul ℝ ℝ, vol3] η) :=
    hηc.contDiff_convolution_right (lsmul ℝ ℝ) hf hη
  set ψ : R3 → ℝ := fun s => η (x - s) with hψdef
  have hψ : ψ ∈ testFns univ :=
    ⟨hη.comp (contDiff_const.sub contDiff_id),
      hηc.comp_homeomorph ((Homeomorph.neg R3).trans (Homeomorph.addLeft x)), subset_univ _⟩
  have key := hΔ ψ hψ
  rw [laplacian_eq_sum_dir (hF.of_le (by simp))]
  simp_rw [fderiv_fderiv_conv_apply hf hη hηc, convolution_def, lsmul_apply, smul_eq_mul]
  have hint : ∀ i, Integrable (fun t => f t *
      fderiv ℝ (fun z => fderiv ℝ η z (eb i)) (x - t) (eb i)) vol3 := by
    intro i
    have := (hηc.fderiv_apply ℝ (eb i) |>.fderiv_apply ℝ (eb i)).convolutionExists_right
      (lsmul ℝ ℝ) hf (contDiff_dir (contDiff_dir hη _) _).continuous x
    simpa [ConvolutionExistsAt, lsmul_apply] using this
  rw [← integral_finsetSum _ fun i _ => hint i]
  simp_rw [← Finset.mul_sum, ← laplacian_reflect hη x]
  exact key

end Conv

section Moll
open ContinuousLinearMap
open scoped Convolution

theorem conv_swap (b : ContDiffBump (0 : R3)) (f : R3 → ℝ) :
    (b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] f) = (f ⋆[lsmul ℝ ℝ, vol3] b.normed vol3) := by
  funext y
  rw [convolution_lsmul_swap, convolution_def]
  simp only [lsmul_apply, smul_eq_mul, mul_comm]

end Moll

section Bound
open ContinuousLinearMap
open scoped Convolution

end Bound

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence
(sequential Banach–Alaoglu and the Riesz representation). -/
theorem weak_subseq_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (x : ℕ → E) (R : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ R) :
    ∃ G : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ w : E, Tendsto (fun n => ⟪x (φ n), w⟫_ℝ) atTop (𝓝 ⟪G, w⟫_ℝ) := by
  let y : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (x n))
  have hy : ∀ n, y n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := by
    intro n
    simp [y, hx n]
  obtain ⟨a, -, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := E) 0 R hy
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual a), φ, hφ, fun w => ?_⟩
  have := (WeakDual.eval_continuous (𝕜 := ℝ) (E := E) w).continuousAt.tendsto.comp ht
  simp only [InnerProductSpace.toDual_symm_apply] at this ⊢
  refine this.congr (fun n => ?_)
  simp [y, Function.comp, InnerProductSpace.toDual_apply_apply]

section Main
open ContinuousLinearMap
open scoped Convolution

end Main

end CoulombSystems.LocalH1
