import ThermalCrystals.Ground.HarmonicTangent.PowerUniqueness
import Mathlib.Topology.Algebra.MvPolynomial

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology BigOperators

set_option maxHeartbeats 800000

def diagonalMoment (D : MvPolynomial (Fin 3) ℂ) (j : ℕ) : ℂ :=
  ∫ x, gExp 1 x * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
    (MvPolynomial.homogeneousComponent j D)

lemma eval_smul_polynomial_powerSum (D : MvPolynomial (Fin 3) ℂ) (s : ℝ) (x : Space) :
    MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D =
      powerSum D.totalDegree
        (fun j => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          (MvPolynomial.homogeneousComponent j D)) s := by
  rw [eval_smul_homogeneous_sum D (le_refl D.totalDegree) s x]
  unfold powerSum
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  push_cast
  rfl

lemma powerSum_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N r : ℕ} (hr : r ≤ N) (A : ℕ → E) (hzero : ∀ j < r, A j = 0) (s : ℝ) :
    powerSum N A s = s ^ r • powerSum (N - r) (fun j => A (r + j)) s := by
  unfold powerSum
  rw [show N + 1 = r + (N - r + 1) by omega, Finset.sum_range_add]
  have hz : ∑ j ∈ Finset.range r, s ^ j • A j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.mp hj), smul_zero]
  rw [hz, zero_add, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, ← pow_add]

lemma powerSum_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (A : ℕ → E) {s : ℝ} (hs : s ≠ 0) :
    powerSum N A s = s ^ N • powerSum N (fun j => A (N - j)) s⁻¹ := by
  rw [powerSum, ← Finset.sum_range_reflect (fun j => s ^ j • A j) (N + 1)]
  simp only [powerSum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel_left, smul_smul]
  congr 2
  rw [show N + 1 - 1 - j = N - j by omega, inv_pow, ← pow_sub₀ s hs hjN]

lemma diagonal_powerSum_identity {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) (θ : Mollifier) (D : MvPolynomial (Fin 3) ℂ)
    (hD : ∀ ξ, tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) (b : ℝ) (hb : 0 < b) :
    powerSum D.totalDegree (diagonalMoment D) b = ((b ^ (2 * ℓ) : ℝ) : ℂ) := by
  have hreal (x : Space) : tangentKernel θ Λ x x = ((tangentKernel θ Λ x x).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [tangentKernel_diag_im hΛ θ]
  have hleft : (∫ x, gExp b x * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D) =
      ((b ^ (3 + 2 * ℓ) : ℝ) : ℂ) := by
    calc
      _ = ∫ x, ((Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) *
          (tangentKernel θ Λ x x).re : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [← hD x, hreal]
        simp [gExp]
      _ = ((∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) *
          (tangentKernel θ Λ x x).re : ℝ) : ℂ) := integral_complex_ofReal
      _ = _ := by rw [hg b hb]
  have hcomp := gaussian_scaled_component_sum D (le_refl D.totalDegree) hb
  rw [hleft] at hcomp
  have hfactor : (∑ j ∈ Finset.range (D.totalDegree + 1), (b : ℂ) ^ (3 + j) *
      diagonalMoment D j) = (b : ℂ) ^ 3 * powerSum D.totalDegree (diagonalMoment D) b := by
    rw [powerSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast
    rw [mul_assoc]
    rfl
  change ((b ^ (3 + 2 * ℓ) : ℝ) : ℂ) =
    ∑ j ∈ Finset.range (D.totalDegree + 1), (b : ℂ) ^ (3 + j) * diagonalMoment D j at hcomp
  rw [hfactor] at hcomp
  have hbC : (b : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne')
  apply mul_left_cancel₀ hbC
  rw [← hcomp]
  have hpow : b ^ (3 + 2 * ℓ) = b ^ (3 : ℝ) * b ^ (2 * ℓ) :=
    Real.rpow_add hb 3 (2 * ℓ)
  rw [hpow]
  push_cast
  ring_nf
  norm_cast
  ring

lemma diagonal_exponent_natural {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) (D : MvPolynomial (Fin 3) ℂ)
    (hD : ∀ ξ, tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) :
    ∃ m ≤ D.totalDegree, 2 * ℓ = (m : ℝ) ∧
      ∀ j ≤ D.totalDegree, j ≠ m → diagonalMoment D j = 0 := by
  have hl : 0 ≤ ℓ := ell_nonneg hΛ harm θ hg
  exact complexPowerSum_eq_rpow_exists_nat (by linarith)
    (diagonal_powerSum_identity hΛ θ D hD hg)

lemma eval_lowest_component_real_nonneg (D : MvPolynomial (Fin 3) ℂ)
    (hreal : ∀ x : Space, (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).im = 0)
    (hnonneg : ∀ x : Space, 0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).re)
    {r : ℕ} (hr : r ≤ D.totalDegree)
    (hbelow : ∀ j < r, MvPolynomial.homogeneousComponent j D = 0) (x : Space) :
    (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
      (MvPolynomial.homogeneousComponent r D)).im = 0 ∧
    0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
      (MvPolynomial.homogeneousComponent r D)).re := by
  let A := fun j => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
    (MvPolynomial.homogeneousComponent j D)
  let Q := fun s => powerSum (D.totalDegree - r) (fun j => A (r + j)) s
  let F := fun s : ℝ => ((s ^ r : ℝ)⁻¹ : ℂ) *
    MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D
  have hAz (j : ℕ) (hj : j < r) : A j = 0 := by
    dsimp [A]
    rw [hbelow j hj]
    simp
  have hF (s : ℝ) (hs : 0 < s) : F s = Q s := by
    dsimp only [F, Q]
    rw [eval_smul_polynomial_powerSum, powerSum_shift hr A hAz]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    have hp : ((s ^ r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hs.ne')
    field_simp [hp]
    rfl
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 (A r)) := by
    simpa only [Q, Nat.add_zero] using
      tendsto_powerSum_nhdsGT_zero (D.totalDegree - r) (fun j => A (r + j))
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (A r)) := by
    apply hQ.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hF s hs).symm
  have hrealcast (s : ℝ) : MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D =
      ((MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hreal (s • x)
  have hFreal (s : ℝ) : F s =
      ((MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D).re / s ^ r : ℝ) := by
    dsimp only [F]
    rw [hrealcast]
    simp [div_eq_mul_inv, mul_comm]
  have hrelim : Tendsto (fun s : ℝ =>
      (MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D).re / s ^ r)
      (𝓝[>] 0) (𝓝 (A r).re) := by
    have hm := Complex.continuous_re.continuousAt.tendsto.comp hlim
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (F s).re = _
    rw [hFreal]
    norm_cast
  have himlim : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 (A r).im) := by
    have hm := Complex.continuous_im.continuousAt.tendsto.comp hlim
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (F s).im = _
    rw [hFreal]
    norm_cast
  have him : (A r).im = 0 := tendsto_nhds_unique himlim tendsto_const_nhds
  refine ⟨him, ?_⟩
  change 0 ≤ (A r).re
  apply ge_of_tendsto hrelim
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_nonneg (hnonneg _) (pow_nonneg hs.le _)

lemma eval_highest_component_real_nonneg (D : MvPolynomial (Fin 3) ℂ)
    (hreal : ∀ x : Space, (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).im = 0)
    (hnonneg : ∀ x : Space, 0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).re)
    (x : Space) :
    (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
      (MvPolynomial.homogeneousComponent D.totalDegree D)).im = 0 ∧
    0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
      (MvPolynomial.homogeneousComponent D.totalDegree D)).re := by
  let N := D.totalDegree
  let A := fun j => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
    (MvPolynomial.homogeneousComponent j D)
  let Q := fun s : ℝ => powerSum N (fun j => A (N - j)) s⁻¹
  let F := fun s : ℝ => ((s ^ N : ℝ)⁻¹ : ℂ) *
    MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D
  have hF (s : ℝ) (hs : 0 < s) : F s = Q s := by
    dsimp only [F, Q]
    rw [eval_smul_polynomial_powerSum, powerSum_reverse N A hs.ne']
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    have hp : ((s ^ N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hs.ne')
    field_simp [hp]
    rfl
  have hQ : Tendsto Q atTop (𝓝 (A N)) := by
    have hc : Tendsto (powerSum N (fun j => A (N - j))) (𝓝 0)
        (𝓝 (powerSum N (fun j => A (N - j)) 0)) :=
      (continuous_powerSum N (fun j => A (N - j))).continuousAt
    have ht := hc.comp tendsto_inv_atTop_zero
    have hzero : powerSum N (fun j => A (N - j)) 0 = A N := by
      simp [powerSum, Finset.sum_range_succ']
    simpa only [Q, Function.comp_def, hzero] using ht
  have hlim : Tendsto F atTop (𝓝 (A N)) := by
    apply hQ.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (hF s hs).symm
  have hrealcast (s : ℝ) : MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D =
      ((MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hreal (s • x)
  have hFreal (s : ℝ) : F s =
      ((MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D).re / s ^ N : ℝ) := by
    dsimp only [F]
    rw [hrealcast]
    simp [div_eq_mul_inv, mul_comm]
  have hrelim : Tendsto (fun s : ℝ =>
      (MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D).re / s ^ N)
      atTop (𝓝 (A N).re) := by
    have hm := Complex.continuous_re.continuousAt.tendsto.comp hlim
    apply hm.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    change (F s).re = _
    rw [hFreal]
    norm_cast
  have himlim : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (A N).im) := by
    have hm := Complex.continuous_im.continuousAt.tendsto.comp hlim
    apply hm.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    change (F s).im = _
    rw [hFreal]
    norm_cast
  have him : (A N).im = 0 := tendsto_nhds_unique himlim tendsto_const_nhds
  refine ⟨him, ?_⟩
  change 0 ≤ (A N).re
  apply ge_of_tendsto hrelim
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact div_nonneg (hnonneg _) (pow_nonneg hs.le _)

lemma continuous_eval_space (P : MvPolynomial (Fin 3) ℂ) :
    Continuous (fun x : Space => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P) :=
  (MvPolynomial.continuous_eval P).comp (by fun_prop)

lemma diagonalMoment_ne_zero_of_real_nonneg {D : MvPolynomial (Fin 3) ℂ} {r : ℕ}
    (hcomp : MvPolynomial.homogeneousComponent r D ≠ 0)
    (hcompReal : ∀ x : Space,
      (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)).im = 0 ∧
      0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)).re) :
    diagonalMoment D r ≠ 0 := by
  have hex : ∃ x : Space, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
      (MvPolynomial.homogeneousComponent r D) ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hcomp
    apply complex_polynomial_eq_zero_of_eval_real
    intro coords
    exact hn (WithLp.toLp 2 coords)
  obtain ⟨x, hx⟩ := hex
  have hxre : 0 < (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
      (MvPolynomial.homogeneousComponent r D)).re := by
    have hh := (hcompReal x).2
    apply lt_of_le_of_ne hh
    intro hz
    apply hx
    apply Complex.ext
    · simpa using hz.symm
    · simp [(hcompReal x).1]
  have hI := integrable_gaussian_eval (MvPolynomial.homogeneousComponent r D)
  have hIr : Integrable (fun y : Space => Real.exp (-‖y‖ ^ 2 / 2) *
      (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)).re) := by
    have hr := Complex.reCLM.integrable_comp hI
    convert hr using 1
    ext y
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hcont : Continuous (fun y : Space => Real.exp (-‖y‖ ^ 2 / 2) *
      (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)).re) := by
    change Continuous ((fun y : Space => Real.exp (-‖y‖ ^ 2 / 2)) *
      (fun y => (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)).re))
    apply Continuous.mul
    · simpa only [one_pow, mul_one] using gaussian_continuous 1
    · exact Complex.continuous_re.comp
        (continuous_eval_space (MvPolynomial.homogeneousComponent r D))
  have hpos : 0 < ∫ y : Space, Real.exp (-‖y‖ ^ 2 / 2) *
      (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)).re := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := x) hcont hIr
    · intro y
      exact mul_nonneg (Real.exp_pos _).le (hcompReal y).2
    · exact mul_ne_zero (Real.exp_ne_zero _) hxre.ne'
  have hI' : Integrable (fun y : Space => gExp 1 y *
      MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)) := by
    simpa only [gExp, one_pow, mul_one] using hI
  have hmre : (diagonalMoment D r).re = ∫ y : Space, Real.exp (-‖y‖ ^ 2 / 2) *
      (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)).re := by
    have hm := Complex.reCLM.integral_comp_comm hI'
    unfold diagonalMoment
    change Complex.reCLM (∫ y : Space, gExp 1 y *
      MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent r D)) = _
    rw [← hm]
    apply integral_congr_ae
    filter_upwards with y
    simp only [Complex.reCLM_apply, gExp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, one_pow, mul_one]
  intro hz
  rw [hz] at hmre
  simp only [Complex.zero_re] at hmre
  linarith

lemma diagonalPolynomial_ne_zero {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (θ : Mollifier) (D : MvPolynomial (Fin 3) ℂ)
    (hD : ∀ ξ, tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) : D ≠ 0 := by
  intro hz
  have hone := hg 1 zero_lt_one
  have hzero : (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * (1 : ℝ) ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = 0 := by
    calc
      _ = ∫ _ : Space, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        rw [hD, hz]
        simp
      _ = 0 := by simp
  rw [hzero] at hone
  norm_num at hone

lemma homogeneousComponent_totalDegree_ne_zero {D : MvPolynomial (Fin 3) ℂ} (hD : D ≠ 0) :
    MvPolynomial.homogeneousComponent D.totalDegree D ≠ 0 := by
  intro htop
  have hle (j : ℕ) : (MvPolynomial.homogeneousComponent j D).totalDegree ≤ j := by
    by_cases hj : MvPolynomial.homogeneousComponent j D = 0
    · simp [hj]
    · exact (MvPolynomial.homogeneousComponent_isHomogeneous j D).totalDegree hj |>.le
  have hsum : D = ∑ j ∈ Finset.range D.totalDegree, MvPolynomial.homogeneousComponent j D := by
    calc
      D = ∑ j ∈ Finset.range (D.totalDegree + 1), MvPolynomial.homogeneousComponent j D :=
        (MvPolynomial.sum_homogeneousComponent D).symm
      _ = _ := by rw [Finset.sum_range_succ, htop, add_zero]
  by_cases hN : D.totalDegree = 0
  · rw [hN] at hsum
    simp at hsum
    exact hD hsum
  · have hdeg : D.totalDegree ≤ D.totalDegree - 1 := by
      calc
        D.totalDegree = (∑ j ∈ Finset.range D.totalDegree,
            MvPolynomial.homogeneousComponent j D).totalDegree := congrArg _ hsum
        _ ≤ D.totalDegree - 1 := by
          apply MvPolynomial.totalDegree_finsetSum_le
          intro j hj
          exact (hle j).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    omega

lemma diagonal_isHomogeneous {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) (D : MvPolynomial (Fin 3) ℂ)
    (hD : ∀ ξ, tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) :
    ∃ m : ℕ, 2 * ℓ = (m : ℝ) ∧ D.IsHomogeneous m := by
  obtain ⟨m, hm, hqm, hmoment⟩ := diagonal_exponent_natural hΛ harm θ D hD hg
  have hDne := diagonalPolynomial_ne_zero θ D hD hg
  have hreal (x : Space) : (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).im = 0 := by
    rw [← hD]
    exact tangentKernel_diag_im hΛ θ x
  have hnonneg (x : Space) : 0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).re := by
    rw [← hD]
    exact tangentKernel_diag_nonneg hΛ θ x
  have htop := homogeneousComponent_totalDegree_ne_zero hDne
  have htopReal := eval_highest_component_real_nonneg D hreal hnonneg
  have htopMoment : diagonalMoment D D.totalDegree ≠ 0 :=
    diagonalMoment_ne_zero_of_real_nonneg htop htopReal
  have hdegree : D.totalDegree = m := by
    by_contra hne
    exact htopMoment (hmoment D.totalDegree le_rfl hne)
  have hNoLower : ¬ ∃ j, j < m ∧ MvPolynomial.homogeneousComponent j D ≠ 0 := by
    intro hex
    let S := (Finset.range m).filter (fun j => MvPolynomial.homogeneousComponent j D ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨j, hjm, hj⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj⟩⟩
    let r := S.min' hS
    have hrmem : r ∈ S := S.min'_mem hS
    have hr := Finset.mem_filter.mp hrmem
    have hrm : r < m := Finset.mem_range.mp hr.1
    have hbelow : ∀ j < r, MvPolynomial.homogeneousComponent j D = 0 := by
      intro j hjr
      by_contra hj
      have hjrS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hjr.trans hrm), hj⟩
      have hle := S.min'_le j hjrS
      exact (not_le_of_gt hjr) hle
    have hrReal := eval_lowest_component_real_nonneg D hreal hnonneg
      (by omega : r ≤ D.totalDegree) hbelow
    have hrMoment : diagonalMoment D r ≠ 0 :=
      diagonalMoment_ne_zero_of_real_nonneg hr.2 hrReal
    exact hrMoment (hmoment r (by omega) (by omega))
  have hcomponents : ∀ j ≤ D.totalDegree, j ≠ m → MvPolynomial.homogeneousComponent j D = 0 := by
    intro j hj hjm
    by_cases hlower : j < m
    · by_contra hjne
      exact hNoLower ⟨j, hlower, hjne⟩
    · rw [hdegree] at hj
      omega
  have hEq : D = MvPolynomial.homogeneousComponent m D := by
    calc
      D = ∑ j ∈ Finset.range (D.totalDegree + 1), MvPolynomial.homogeneousComponent j D :=
        (MvPolynomial.sum_homogeneousComponent D).symm
      _ = ∑ j ∈ Finset.range (m + 1), MvPolynomial.homogeneousComponent j D := by rw [hdegree]
      _ = MvPolynomial.homogeneousComponent m D := by
        apply Finset.sum_eq_single m
        · intro j hj hjm
          apply hcomponents j _ hjm
          rw [hdegree]
          exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        · simp
  refine ⟨m, hqm, ?_⟩
  rw [hEq]
  exact MvPolynomial.homogeneousComponent_isHomogeneous m D

lemma exists_mul_two_of_homogeneous_nonnegative {D : MvPolynomial (Fin 3) ℂ} {m : ℕ}
    (hDne : D ≠ 0) (hhom : D.IsHomogeneous m)
    (hreal : ∀ x : Space, (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).im = 0)
    (hnonneg : ∀ x : Space, 0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).re) :
    ∃ k : ℕ, m = 2 * k := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨k, hk⟩ := he
    exact ⟨k, by omega⟩
  · exfalso
    apply hDne
    apply complex_polynomial_eq_zero_of_eval_real
    intro coords
    let x : Space := WithLp.toLp 2 coords
    have hneg (y : Space) : MvPolynomial.eval (fun i => (((-y) : Space) i : ℂ)) D =
        -MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) D := by
      have hev := hhom.eval_smul (-1 : ℂ) (fun i => ((y i : ℝ) : ℂ))
      convert hev using 1
      · apply congrArg (fun v : Fin 3 → ℂ => MvPolynomial.eval v D)
        funext i
        simp
      · rw [ho.neg_one_pow]
        simp
    have hzero (y : Space) : MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) D = 0 := by
      have hy := hnonneg y
      have hny := hnonneg (-y)
      rw [hneg y] at hny
      simp only [Complex.neg_re] at hny
      have hyre : (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) D).re = 0 := by linarith
      apply Complex.ext
      · simpa using hyre
      · simp [hreal]
    simpa [x] using hzero x

end ThermalCrystals.Ground.HarmonicTangent
