import ThermalCrystals.Ground.TangentAngularMoments

set_option maxHeartbeats 800000

/-!
# The angular trace constant in Consequence (T-ii)
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground.TangentPhysical

open MvPolynomial KHTInterface

variable {m : ℕ}

private theorem conj_crossRadiusTest (η : ℝ → ℝ) (a : Fin (2 * m + 1)) (x : Phys) :
    starRingEnd ℂ (crossRadiusTest m η a x) = crossRadiusTest m η a x := by
  simp [crossRadiusTest]

private theorem integrable_testSolid (η : ℝ → ℝ)
    (htest : ∀ a, IsTest (crossRadiusTest m η a)) (a b : Fin (2 * m + 1)) :
    Integrable (fun x => crossRadiusTest m η a x * (sphHarm m b x : ℂ)) := by
  exact ((htest a).1.continuous.mul
    (Complex.continuous_ofReal.comp (continuous_sphHarm m b))).integrable_of_hasCompactSupport
      (htest a).2.mul_right

private theorem integrable_testSolid_conj (η : ℝ → ℝ)
    (htest : ∀ a, IsTest (crossRadiusTest m η a)) (a b : Fin (2 * m + 1)) :
    Integrable (fun x => starRingEnd ℂ (crossRadiusTest m η a x) * (sphHarm m b x : ℂ)) := by
  simpa only [conj_crossRadiusTest] using integrable_testSolid η htest a b

private theorem tangentForm_crossRadiusTest_matrix (Λ : (Phys → ℂ) → (Phys → ℂ) → ℂ)
    (θ : Mollifier) (η : ℝ → ℝ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => tangentKernel θ Λ ξ ζ) Set.univ)
    (hcont : Continuous (fun p : Phys × Phys => tangentKernel θ Λ p.1 p.2))
    (hherm : ∀ ξ ζ, tangentKernel θ Λ ζ ξ = starRingEnd ℂ (tangentKernel θ Λ ξ ζ))
    (hrep : ∀ φ h, IsTest φ → IsTest h →
      Λ φ h = ∫ ξ, ∫ ζ, φ ξ * starRingEnd ℂ (h ζ) * tangentKernel θ Λ ξ ζ)
    (htest : ∀ a, IsTest (crossRadiusTest m η a)) (a : Fin (2 * m + 1)) :
    Λ (crossRadiusTest m η a) (crossRadiusTest m η a) =
      (crossRadiusI m η : ℂ) ^ 2 * kernelMatrix (tangentKernel θ Λ) hpoly hharm a a := by
  rw [hrep _ _ (htest a) (htest a)]
  have hpoint (ξ ζ : Phys) :
      crossRadiusTest m η a ξ * starRingEnd ℂ (crossRadiusTest m η a ζ) *
          tangentKernel θ Λ ξ ζ =
        ∑ b, ∑ d, kernelMatrix (tangentKernel θ Λ) hpoly hharm b d *
          (crossRadiusTest m η a ξ * (sphHarm m b ξ : ℂ)) *
            (starRingEnd ℂ (crossRadiusTest m η a ζ) * (sphHarm m d ζ : ℂ)) := by
    rw [kernel_matrix_expansion (tangentKernel θ Λ) hpoly hharm hcont hherm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  calc
    _ = ∫ ξ, ∫ ζ, ∑ b, ∑ d, kernelMatrix (tangentKernel θ Λ) hpoly hharm b d *
          (crossRadiusTest m η a ξ * (sphHarm m b ξ : ℂ)) *
            (starRingEnd ℂ (crossRadiusTest m η a ζ) * (sphHarm m d ζ : ℂ)) := by
      apply integral_congr_ae
      filter_upwards with ξ
      apply integral_congr_ae
      filter_upwards with ζ
      exact hpoint ξ ζ
    _ = ∑ b, ∑ d, kernelMatrix (tangentKernel θ Λ) hpoly hharm b d *
          (∫ ξ, crossRadiusTest m η a ξ * (sphHarm m b ξ : ℂ)) *
            (∫ ζ, starRingEnd ℂ (crossRadiusTest m η a ζ) * (sphHarm m d ζ : ℂ)) :=
      integral_integral_finsetSum _ _ _ (integrable_testSolid η htest a)
        (integrable_testSolid_conj η htest a)
    _ = (crossRadiusI m η : ℂ) ^ 2 * kernelMatrix (tangentKernel θ Λ) hpoly hharm a a := by
      have hconj (b : Fin (2 * m + 1)) :
          (∫ ζ, starRingEnd ℂ (crossRadiusTest m η a ζ) * (sphHarm m b ζ : ℂ)) =
            (crossRadiusI m η : ℂ) * if a = b then 1 else 0 := by
        simp only [conj_crossRadiusTest, integral_crossRadiusTest_sphHarm]
      simp only [integral_crossRadiusTest_sphHarm, hconj]
      simp
      ring

private theorem integrable_gaussian_complex (a b : Fin (2 * m + 1)) :
    Integrable (fun x => (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) *
      (sphHarm m a x : ℂ) * (sphHarm m b x : ℂ)) := by
  apply Integrable.congr ((integrable_gaussian_sphHarm_mul a b).ofReal (𝕜 := ℂ))
  filter_upwards with x
  simp [Complex.ofReal_exp, mul_assoc]

private theorem integrable_gaussian_kernel (Λ : (Phys → ℂ) → (Phys → ℂ) → ℂ)
    (θ : Mollifier)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => tangentKernel θ Λ ξ ζ) Set.univ)
    (hcont : Continuous (fun p : Phys × Phys => tangentKernel θ Λ p.1 p.2))
    (hherm : ∀ ξ ζ, tangentKernel θ Λ ζ ξ = starRingEnd ℂ (tangentKernel θ Λ ξ ζ)) :
    Integrable (fun ξ => (Real.exp (-‖ξ‖ ^ 2 / 2) : ℂ) * tangentKernel θ Λ ξ ξ) := by
  have heq : (fun ξ => (Real.exp (-‖ξ‖ ^ 2 / 2) : ℂ) * tangentKernel θ Λ ξ ξ) =
      fun ξ => ∑ a, ∑ b, kernelMatrix (tangentKernel θ Λ) hpoly hharm a b *
        ((Real.exp (-‖ξ‖ ^ 2 / 2) : ℂ) * (sphHarm m a ξ : ℂ) * (sphHarm m b ξ : ℂ)) := by
    funext ξ
    rw [kernel_matrix_expansion (tangentKernel θ Λ) hpoly hharm hcont hherm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [heq]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro b _
  exact (integrable_gaussian_complex a b).const_mul _

private theorem integral_finsetSum_two {ι : Type*} [Fintype ι]
    (c : ι → ι → ℂ) (g : ι → ι → Phys → ℂ) (hg : ∀ a b, Integrable (g a b)) :
    (∫ x, ∑ a, ∑ b, c a b * g a b x) = ∑ a, ∑ b, c a b * ∫ x, g a b x := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_const_mul]
    · intro b _
      exact (hg a b).const_mul _
  · intro a _
    exact integrable_finsetSum _ fun b _ => (hg a b).const_mul _

private theorem gaussian_kernel_matrix (Λ : (Phys → ℂ) → (Phys → ℂ) → ℂ)
    (θ : Mollifier)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => tangentKernel θ Λ ξ ζ) Set.univ)
    (hcont : Continuous (fun p : Phys × Phys => tangentKernel θ Λ p.1 p.2))
    (hherm : ∀ ξ ζ, tangentKernel θ Λ ζ ξ = starRingEnd ℂ (tangentKernel θ Λ ξ ζ)) :
    (∫ ξ, (Real.exp (-‖ξ‖ ^ 2 / 2) : ℂ) * tangentKernel θ Λ ξ ξ) =
      (crossRadiusGamma m : ℂ) * ∑ a, kernelMatrix (tangentKernel θ Λ) hpoly hharm a a := by
  have heq := congrArg (fun f : Phys → ℂ => ∫ ξ, f ξ)
    (show (fun ξ => (Real.exp (-‖ξ‖ ^ 2 / 2) : ℂ) * tangentKernel θ Λ ξ ξ) =
      fun ξ => ∑ a, ∑ b, kernelMatrix (tangentKernel θ Λ) hpoly hharm a b *
        ((Real.exp (-‖ξ‖ ^ 2 / 2) : ℂ) * (sphHarm m a ξ : ℂ) * (sphHarm m b ξ : ℂ)) from by
      funext ξ
      rw [kernel_matrix_expansion (tangentKernel θ Λ) hpoly hharm hcont hherm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring)
  rw [heq, integral_finsetSum_two _ _ (fun a b =>
    integrable_gaussian_complex a b)]
  simp only [integral_gaussian_sphHarm_mul_complex]
  simp
  rw [← Finset.sum_mul]
  ring

/-- The trace identity behind Consequence (T-ii). -/
theorem sum_tangentForm_crossRadiusTest_re (Λ : (Phys → ℂ) → (Phys → ℂ) → ℂ)
    (θ : Mollifier) (η : ℝ → ℝ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => tangentKernel θ Λ ξ ζ) Set.univ)
    (hcont : Continuous (fun p : Phys × Phys => tangentKernel θ Λ p.1 p.2))
    (hherm : ∀ ξ ζ, tangentKernel θ Λ ζ ξ = starRingEnd ℂ (tangentKernel θ Λ ξ ζ))
    (hrep : ∀ φ h, IsTest φ → IsTest h →
      Λ φ h = ∫ ξ, ∫ ζ, φ ξ * starRingEnd ℂ (h ζ) * tangentKernel θ Λ ξ ζ)
    (hgauss : ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) * (tangentKernel θ Λ ξ ξ).re = 1)
    (htest : ∀ a, IsTest (crossRadiusTest m η a)) :
    (∑ a, (Λ (crossRadiusTest m η a) (crossRadiusTest m η a)).re) =
      crossRadiusTangentConstant m η := by
  let c := kernelMatrix (tangentKernel θ Λ) hpoly hharm
  have hform (a : Fin (2 * m + 1)) :
      Λ (crossRadiusTest m η a) (crossRadiusTest m η a) =
        (crossRadiusI m η : ℂ) ^ 2 * c a a :=
    tangentForm_crossRadiusTest_matrix Λ θ η hpoly hharm hcont hherm hrep htest a
  have hgc := gaussian_kernel_matrix Λ θ hpoly hharm hcont hherm
  have hre := congrArg Complex.re hgc
  have hrealint := Complex.reCLM.integral_comp_comm
    (integrable_gaussian_kernel Λ θ hpoly hharm hcont hherm)
  simp only [Complex.reCLM_apply] at hrealint
  rw [← hrealint] at hre
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hgauss, Complex.re_sum, Complex.one_re, Complex.mul_im, mul_zero, add_zero] at hre
  have hgamma : crossRadiusGamma m ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hre
    norm_num at hre
  rw [← Complex.re_sum] at hre
  change 1 = crossRadiusGamma m * (∑ a, c a a).re at hre
  have htrace : (∑ a, c a a).re = 1 / crossRadiusGamma m := by
    apply (eq_div_iff hgamma).2
    rw [mul_comm]
    exact hre.symm
  unfold crossRadiusTangentConstant
  simp_rw [hform]
  have hterm (a : Fin (2 * m + 1)) :
      (((crossRadiusI m η : ℂ) ^ 2 * c a a).re) = crossRadiusI m η ^ 2 * (c a a).re := by
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Complex.re_sum, htrace]
  ring

end ThermalCrystals.Ground.TangentPhysical
