import ThermalCrystals.Ground.TangentSolidHarmonics

/-!
# Angular moments and the trace of a harmonic tangent kernel
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground.TangentPhysical

open MvPolynomial KHTInterface

variable {m : ℕ}

/-- A polynomial representing the first slot of a tangent kernel. -/
def kernelPoly (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p) (ζ : Phys) :
    MvPolynomial (Fin 3) ℂ := (hpoly ζ).choose

theorem kernelPoly_homogeneous (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p) (ζ : Phys) :
    (kernelPoly Γ hpoly ζ).IsHomogeneous m := (hpoly ζ).choose_spec.1

theorem kernelPoly_eval (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p) (ζ ξ : Phys) :
    Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) (kernelPoly Γ hpoly ζ) :=
  (hpoly ζ).choose_spec.2 ξ

/-- First-slot coefficients of the kernel in the canonical solid-harmonic basis. -/
def kernelFirstCoeff (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => Γ ξ ζ) Set.univ)
    (ζ : Phys) (a : Fin (2 * m + 1)) : ℂ :=
  complexSphCoeff (kernelPoly Γ hpoly ζ) (kernelPoly_homogeneous Γ hpoly ζ) (by
    simpa only [kernelPoly_eval Γ hpoly ζ] using hharm ζ) a

theorem kernel_first_expansion (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => Γ ξ ζ) Set.univ) (ξ ζ : Phys) :
    Γ ξ ζ = ∑ a, kernelFirstCoeff Γ hpoly hharm ζ a * (sphHarm m a ξ : ℂ) := by
  rw [kernelPoly_eval Γ hpoly ζ]
  exact eval_eq_sum_complexSphCoeff _ _ _ _

private theorem integral_sphHarm_mul_complex (a b : Fin (2 * m + 1)) :
    (∫ u, (sphHarm m a u : ℂ) * (sphHarm m b u : ℂ) ∂sphMeasure) =
      if a = b then 1 else 0 := by
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  have h := integral_sphHarm_mul m a m b
  rw [h]
  split_ifs <;> simp_all

private theorem kernelFirstCoeff_eq_integral (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => Γ ξ ζ) Set.univ)
    (ζ : Phys) (a : Fin (2 * m + 1)) :
    kernelFirstCoeff Γ hpoly hharm ζ a =
      ∫ u, (sphHarm m a u : ℂ) * Γ u ζ ∂sphMeasure := by
  symm
  calc
    _ = ∫ u, (sphHarm m a u : ℂ) *
        (∑ b, kernelFirstCoeff Γ hpoly hharm ζ b * (sphHarm m b u : ℂ)) ∂sphMeasure := by
      apply integral_congr_ae
      filter_upwards with u
      rw [← kernel_first_expansion Γ hpoly hharm]
    _ = ∫ u, ∑ b, kernelFirstCoeff Γ hpoly hharm ζ b *
        ((sphHarm m a u : ℂ) * (sphHarm m b u : ℂ)) ∂sphMeasure := by
      apply integral_congr_ae
      filter_upwards with u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ b, kernelFirstCoeff Γ hpoly hharm ζ b *
        ∫ u, (sphHarm m a u : ℂ) * (sphHarm m b u : ℂ) ∂sphMeasure := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro b _
        rw [integral_const_mul]
      · intro b _
        exact (continuous_const.mul
          ((Complex.continuous_ofReal.comp
            ((continuous_sphHarm m a).comp continuous_subtype_val)).mul
            (Complex.continuous_ofReal.comp
              ((continuous_sphHarm m b).comp continuous_subtype_val)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = kernelFirstCoeff Γ hpoly hharm ζ a := by
      simp [integral_sphHarm_mul_complex]

/-- The full matrix of a separately harmonic homogeneous kernel. -/
def kernelMatrix (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => Γ ξ ζ) Set.univ) (a b : Fin (2 * m + 1)) : ℂ :=
  ∫ u, (sphHarm m a u : ℂ) * starRingEnd ℂ (kernelFirstCoeff Γ hpoly hharm u b) ∂sphMeasure

private theorem continuous_kernelFirstCoeff (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => Γ ξ ζ) Set.univ)
    (hcont : Continuous (fun p : Phys × Phys => Γ p.1 p.2)) (a : Fin (2 * m + 1)) :
    Continuous (fun u => kernelFirstCoeff Γ hpoly hharm u a) := by
  have hfun : (fun u => kernelFirstCoeff Γ hpoly hharm u a) =
      fun u => ∫ τ, (sphHarm m a τ : ℂ) * Γ τ u ∂sphMeasure := by
    funext u
    exact kernelFirstCoeff_eq_integral Γ hpoly hharm u a
  rw [hfun]
  have hc : Continuous (Function.uncurry
      (fun (u : Phys) (v : sphere (0 : Phys) 1) => (sphHarm m a v : ℂ) * Γ v u)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_sphHarm m a).comp (continuous_subtype_val.comp continuous_snd))).mul
      (hcont.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous
      (f := fun (u : Phys) (v : sphere (0 : Phys) 1) => (sphHarm m a v : ℂ) * Γ v u)
      (s := Set.univ) hc isCompact_univ)

theorem kernelFirstCoeff_second_expansion (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => Γ ξ ζ) Set.univ)
    (hcont : Continuous (fun p : Phys × Phys => Γ p.1 p.2))
    (hherm : ∀ ξ ζ, Γ ζ ξ = starRingEnd ℂ (Γ ξ ζ))
    (ζ : Phys) (a : Fin (2 * m + 1)) :
    kernelFirstCoeff Γ hpoly hharm ζ a =
      ∑ b, kernelMatrix Γ hpoly hharm a b * (sphHarm m b ζ : ℂ) := by
  rw [kernelFirstCoeff_eq_integral Γ hpoly hharm]
  calc
    _ = ∫ u, (sphHarm m a u : ℂ) * starRingEnd ℂ (Γ ζ u) ∂sphMeasure := by
      apply integral_congr_ae
      filter_upwards with u
      rw [hherm]
    _ = ∫ u, (sphHarm m a u : ℂ) * starRingEnd ℂ
        (∑ b, kernelFirstCoeff Γ hpoly hharm u b * (sphHarm m b ζ : ℂ)) ∂sphMeasure := by
      apply integral_congr_ae
      filter_upwards with u
      rw [kernel_first_expansion Γ hpoly hharm]
    _ = ∫ u, ∑ b, ((sphHarm m a u : ℂ) *
        starRingEnd ℂ (kernelFirstCoeff Γ hpoly hharm u b)) * (sphHarm m b ζ : ℂ) ∂sphMeasure := by
      apply integral_congr_ae
      filter_upwards with u
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [map_mul, Complex.conj_ofReal]
      ring
    _ = ∑ b, (∫ u, (sphHarm m a u : ℂ) *
        starRingEnd ℂ (kernelFirstCoeff Γ hpoly hharm u b) ∂sphMeasure) *
          (sphHarm m b ζ : ℂ) := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro b _
        rw [integral_mul_const]
      · intro b _
        exact (((Complex.continuous_ofReal.comp
          ((continuous_sphHarm m a).comp continuous_subtype_val)).mul
          (Complex.continuous_conj.comp
            ((continuous_kernelFirstCoeff Γ hpoly hharm hcont b).comp
              continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).mul_const _
    _ = _ := rfl

theorem kernel_matrix_expansion (Γ : Phys → Phys → ℂ)
    (hpoly : ∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
      ∀ ξ, Γ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p)
    (hharm : ∀ ζ, HarmonicOnNhd (fun ξ => Γ ξ ζ) Set.univ)
    (hcont : Continuous (fun p : Phys × Phys => Γ p.1 p.2))
    (hherm : ∀ ξ ζ, Γ ζ ξ = starRingEnd ℂ (Γ ξ ζ)) (ξ ζ : Phys) :
    Γ ξ ζ = ∑ a, ∑ b, kernelMatrix Γ hpoly hharm a b *
      (sphHarm m a ξ : ℂ) * (sphHarm m b ζ : ℂ) := by
  rw [kernel_first_expansion Γ hpoly hharm]
  simp_rw [kernelFirstCoeff_second_expansion Γ hpoly hharm hcont hherm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem integrable_gaussian_sphHarm_mul (a b : Fin (2 * m + 1)) :
    Integrable (fun x => Real.exp (-‖x‖ ^ 2 / 2) * (sphHarm m a x * sphHarm m b x)) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Phys) 1).exists_bound_of_continuousOn
    (((continuous_sphHarm m a).mul (continuous_sphHarm m b)).norm.continuousOn)
  let D := max C 0
  have hC' (u : sphere (0 : Phys) 1) : ‖sphHarm m a u * sphHarm m b u‖ ≤ C := by
    simpa using hC u u.2
  have hpoint (x : Phys) : ‖sphHarm m a x * sphHarm m b x‖ ≤ D * ‖x‖ ^ (2 * m) := by
    by_cases hx : x = 0
    · subst x
      let u : sphere (0 : Phys) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
      have ha := sphHarm_smul m a 0 (u : Phys)
      have hb := sphHarm_smul m b 0 (u : Phys)
      by_cases hm : m = 0
      · subst m
        simp at ha hb
        rw [ha, hb]
        simp only [norm_zero, Nat.mul_zero, pow_zero, mul_one]
        exact (hC' u).trans (le_max_left C 0)
      · simp [zero_pow hm] at ha hb
        simp [ha, hb, zero_pow (Nat.mul_ne_zero (by decide : 2 ≠ 0) hm)]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      let u : sphere (0 : Phys) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hxn.ne']⟩
      have hu : ‖sphHarm m a u * sphHarm m b u‖ ≤ D :=
        (hC' u).trans (le_max_left C 0)
      have hxu : x = ‖x‖ • (u : Phys) := by
        simp only [u, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      have ha := sphHarm_smul m a ‖x‖ (u : Phys)
      have hb := sphHarm_smul m b ‖x‖ (u : Phys)
      rw [hxu, ha, hb]
      simp only [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg hxn.le,
        norm_eq_of_mem_sphere u, mul_one, norm_smul]
      calc
        ‖x‖ ^ m * ‖sphHarm m a u‖ * (‖x‖ ^ m * ‖sphHarm m b u‖) =
            ‖x‖ ^ (2 * m) * ‖sphHarm m a u * sphHarm m b u‖ := by
          rw [two_mul, pow_add, norm_mul]
          ring
        _ ≤ ‖x‖ ^ (2 * m) * D :=
          mul_le_mul_of_nonneg_left hu (pow_nonneg hxn.le _)
        _ = D * ‖x‖ ^ (2 * m) := mul_comm _ _
  have hr : Integrable (fun x : Phys => D * ‖x‖ ^ (2 * m) * Real.exp (-‖x‖ ^ 2 / 2)) := by
    let f : ℝ → ℝ := fun t => D * t ^ (2 * m) * Real.exp (-t ^ 2 / 2)
    change Integrable (f ‖·‖) volume
    rw [integrable_fun_norm_addHaar volume]
    have hi := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ))
      (s := ((2 * m + 2 : ℕ) : ℝ)) (by norm_num) (by
        have hm : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
        linarith)
    apply IntegrableOn.congr_fun (hi.const_mul D) _ measurableSet_Ioi
    intro t ht
    simp only [f, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul]
    rw [Real.rpow_natCast]
    ring
  apply hr.mono' _ (ae_of_all _ fun x => ?_)
  · exact ((Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)).mul
      ((continuous_sphHarm m a).mul (continuous_sphHarm m b))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    convert mul_le_mul_of_nonneg_left (hpoint x) (Real.exp_pos (-‖x‖ ^ 2 / 2)).le using 1 <;> ring

theorem integral_integral_finsetSum {ι : Type*} [Fintype ι]
    (c : ι → ι → ℂ) (f g : ι → Phys → ℂ)
    (hf : ∀ a, Integrable (f a)) (hg : ∀ a, Integrable (g a)) :
    (∫ ξ, ∫ ζ, ∑ a, ∑ b, c a b * f a ξ * g b ζ) =
      ∑ a, ∑ b, c a b * (∫ ξ, f a ξ) * (∫ ζ, g b ζ) := by
  have hone (a b : ι) (ξ : Phys) :
      (∫ ζ, c a b * f a ξ * g b ζ) = f a ξ * (c a b * ∫ ζ, g b ζ) := by
    calc
      _ = c a b * f a ξ * ∫ ζ, g b ζ := integral_const_mul _ _
      _ = _ := by ring
  have hone' (a b : ι) :
      (∫ ξ, ∫ ζ, c a b * f a ξ * g b ζ) =
        c a b * (∫ ξ, f a ξ) * (∫ ζ, g b ζ) := by
    simp_rw [hone a b]
    rw [integral_mul_const]
    ring
  have hswap (ξ : Phys) :
      (∫ ζ, ∑ a, ∑ b, c a b * f a ξ * g b ζ) =
        ∑ a, ∫ ζ, ∑ b, c a b * f a ξ * g b ζ := by
    rw [integral_finsetSum]
    intro a _
    exact integrable_finsetSum _ fun b _ => (hg b).const_mul _
  simp_rw [hswap]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    have hswap' (ξ : Phys) :
        (∫ ζ, ∑ b, c a b * f a ξ * g b ζ) = ∑ b, ∫ ζ, c a b * f a ξ * g b ζ := by
      rw [integral_finsetSum]
      intro b _
      exact (hg b).const_mul _
    simp_rw [hswap']
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun b _ => hone' a b
    · intro b _
      simp_rw [hone a b]
      exact (hf a).mul_const _
  · intro a _
    have heq : (fun ξ => ∫ ζ, ∑ b, c a b * f a ξ * g b ζ) =
        fun ξ => f a ξ * ∑ b, c a b * ∫ ζ, g b ζ := by
      funext ξ
      rw [integral_finsetSum]
      · simp_rw [hone a]
        rw [Finset.mul_sum]
      · intro b _
        exact (hg b).const_mul _
    rw [heq]
    exact (hf a).mul_const _

theorem crossRadiusY_eq (a : Fin (2 * m + 1)) (x : Phys) :
    crossRadiusY m a x = (‖x‖ ^ m)⁻¹ * sphHarm m a x := by
  unfold crossRadiusY
  rw [sphHarm_smul, inv_pow]

private theorem sphHarm_mul_homogeneous (a b : Fin (2 * m + 1)) :
    ∀ c : ℝ, 0 < c → ∀ x, (fun y => sphHarm m a y * sphHarm m b y) (c • x) =
      c ^ (m + m) * (fun y => sphHarm m a y * sphHarm m b y) x := by
  intro c _ x
  simp only [sphHarm_smul]
  rw [pow_add]
  ring

theorem integral_crossRadiusTest_sphHarm_real (η : ℝ → ℝ) (a b : Fin (2 * m + 1)) :
    (∫ x, (η ‖x‖ * crossRadiusY m a x) * sphHarm m b x) =
      crossRadiusI m η * if a = b then 1 else 0 := by
  have hp := integral_radial_mul_homogeneous (m := m + m)
    (h := fun x => sphHarm m a x * sphHarm m b x)
    (sphHarm_mul_homogeneous (m := m) a b) (fun t => (t ^ m)⁻¹ * η t)
  have heq : (fun x => (η ‖x‖ * crossRadiusY m a x) * sphHarm m b x) =
      fun x => ((‖x‖ ^ m)⁻¹ * η ‖x‖) * (sphHarm m a x * sphHarm m b x) := by
    funext x
    rw [crossRadiusY_eq]
    ring
  rw [heq, hp]
  congr 1
  · unfold crossRadiusI
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    change t ^ (m + m + 2) * ((t ^ m)⁻¹ * η t) = t ^ (m + 2) * η t
    rw [show m + m + 2 = (m + 2) + m by omega, pow_add]
    field_simp [pow_ne_zero m ht0.ne']
  · rw [integral_sphHarm_mul]
    simp

theorem integral_gaussian_sphHarm_mul_real (a b : Fin (2 * m + 1)) :
    (∫ x, Real.exp (-‖x‖ ^ 2 / 2) * (sphHarm m a x * sphHarm m b x)) =
      crossRadiusGamma m * if a = b then 1 else 0 := by
  have hp := integral_radial_mul_homogeneous (m := m + m)
    (h := fun x => sphHarm m a x * sphHarm m b x)
    (sphHarm_mul_homogeneous (m := m) a b) (fun t => Real.exp (-t ^ 2 / 2))
  have hr : (∫ r in Ioi (0 : ℝ), r ^ (m + m + 2) * Real.exp (-r ^ 2 / 2)) =
      crossRadiusGamma m := by
    unfold crossRadiusGamma
    simp only [two_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    ring
  rw [hp, hr, integral_sphHarm_mul]
  simp

theorem integral_crossRadiusTest_sphHarm (η : ℝ → ℝ) (a b : Fin (2 * m + 1)) :
    (∫ x, crossRadiusTest m η a x * (sphHarm m b x : ℂ)) =
      (crossRadiusI m η : ℂ) * if a = b then 1 else 0 := by
  simp_rw [crossRadiusTest, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_crossRadiusTest_sphHarm_real]
  split_ifs <;> simp_all

theorem integral_gaussian_sphHarm_mul_complex (a b : Fin (2 * m + 1)) :
    (∫ x, (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) * (sphHarm m a x : ℂ) * (sphHarm m b x : ℂ)) =
      (crossRadiusGamma m : ℂ) * if a = b then 1 else 0 := by
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  simp_rw [mul_assoc]
  rw [integral_gaussian_sphHarm_mul_real]
  split_ifs <;> simp_all

end ThermalCrystals.Ground.TangentPhysical
