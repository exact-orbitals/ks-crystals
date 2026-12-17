import ThermalCrystals.Ground.HarmonicTangent.DiagonalHomogeneity

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology BigOperators

set_option maxHeartbeats 800000

lemma tangentKernel_growth_fixed_natural {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) (k : ℕ)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * (k : ℝ))) :
    ∀ ζ : Space, ∃ C : ℝ, ∀ ξ,
      ‖tangentKernel θ Λ ξ ζ‖ ≤ C * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, hC, hd⟩ := diagonal_growth_global hΛ harm θ hg
  intro ζ
  refine ⟨Real.sqrt C * Real.sqrt ((tangentKernel θ Λ ζ ζ).re), fun ξ => ?_⟩
  have hb := (tangentKernel_norm_sq_le_diagonal hΛ θ ξ ζ).trans
    (mul_le_mul_of_nonneg_right (hd ξ) (tangentKernel_diag_nonneg hΛ θ ζ))
  have hb' : ‖tangentKernel θ Λ ξ ζ‖ ^ 2 ≤
      (Real.sqrt C * Real.sqrt ((tangentKernel θ Λ ζ ζ).re) * (1 + ‖ξ‖) ^ k) ^ 2 := by
    calc
      _ ≤ C * (1 + ‖ξ‖) ^ (2 * (k : ℝ)) * (tangentKernel θ Λ ζ ζ).re := hb
      _ = _ := by
        rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [show 2 * k = k * 2 by omega, pow_mul]
        simp only [mul_pow, Real.sq_sqrt (tangentKernel_diag_nonneg hΛ θ ζ),
          Real.sq_sqrt hC]
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb'

lemma exists_polynomial_section_fixed_natural {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) (k : ℕ)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * (k : ℝ))) (ζ : Space) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.totalDegree ≤ k ∧ ∀ ξ,
      tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) P := by
  obtain ⟨C, hC⟩ := tangentKernel_growth_fixed_natural hΛ harm θ k hg ζ
  exact ⟨complexTaylorPolynomial (fun ξ => tangentKernel θ Λ ξ ζ) k,
    complexTaylorPolynomial_totalDegree _ _,
    eval_complexTaylorPolynomial (tangentKernel_harmonic_left hΛ harm θ ζ) hC⟩

lemma isHomogeneous_of_eval_smul_bound {P : MvPolynomial (Fin 3) ℂ} {k : ℕ}
    (hdeg : P.totalDegree ≤ k)
    (hbound : ∀ x : Space, ∃ C : ℝ, ∀ s > 0,
      ‖MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) P‖ ≤ C * s ^ k) :
    P.IsHomogeneous k := by
  have hcomponents : ∀ j < k, MvPolynomial.homogeneousComponent j P = 0 := by
    intro j hj
    by_cases hjN : j ≤ P.totalDegree
    · apply complex_polynomial_eq_zero_of_eval_real
      intro coords
      let x : Space := WithLp.toLp 2 coords
      let A := fun n => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent n P)
      obtain ⟨C, hC⟩ := hbound x
      have hb : ∃ C : ℝ, ∀ s > 0, ‖powerSum P.totalDegree A s‖ ≤ C * s ^ (k : ℝ) := by
        refine ⟨C, fun s hs => ?_⟩
        rw [← eval_smul_polynomial_powerSum]
        simpa only [Real.rpow_natCast] using hC s hs
      exact powerSum_coeff_zero_of_bound (A := A) (q := (k : ℝ)) hb j hjN (by exact_mod_cast hj)
    · rw [MvPolynomial.homogeneousComponent_eq_zero j P (lt_of_not_ge hjN)]
  have hsum : P = ∑ j ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent j P := by
    calc
      P = ∑ j ∈ Finset.range (P.totalDegree + 1), MvPolynomial.homogeneousComponent j P :=
        (MvPolynomial.sum_homogeneousComponent P).symm
      _ = _ := by
        apply Finset.sum_subset
        · intro j hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le
            ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hdeg))
        · intro j _ hj
          apply MvPolynomial.homogeneousComponent_eq_zero
          by_contra hn
          apply hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hn))
  have hEq : P = MvPolynomial.homogeneousComponent k P := by
    apply hsum.trans
    apply Finset.sum_eq_single k
    · intro j hj hjk
      exact hcomponents j (Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk)
    · simp
  rw [hEq]
  exact MvPolynomial.homogeneousComponent_isHomogeneous k P

lemma diagonal_eval_smul {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (θ : Mollifier) (D : MvPolynomial (Fin 3) ℂ) {n : ℕ} (hhom : D.IsHomogeneous n)
    (hD : ∀ ξ, tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D)
    (s : ℝ) (ξ : Space) :
    tangentKernel θ Λ (s • ξ) (s • ξ) =
      ((s ^ n : ℝ) : ℂ) * tangentKernel θ Λ ξ ξ := by
  rw [hD, hD]
  have hev := hhom.eval_smul (s : ℂ) (fun i => ((ξ i : ℝ) : ℂ))
  convert hev using 1
  · apply congrArg (fun v : Fin 3 → ℂ => MvPolynomial.eval v D)
    funext i
    simp
  · push_cast
    rfl

lemma section_eval_smul_bound {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) (θ : Mollifier) (D : MvPolynomial (Fin 3) ℂ) {k : ℕ}
    (hhom : D.IsHomogeneous (2 * k))
    (hD : ∀ ξ, tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D)
    (P : MvPolynomial (Fin 3) ℂ) (ζ : Space)
    (hP : ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) P)
    (ξ : Space) : ∃ C : ℝ, ∀ s > 0,
      ‖MvPolynomial.eval (fun i => (((s • ξ) : Space) i : ℂ)) P‖ ≤ C * s ^ k := by
  let dx := (tangentKernel θ Λ ξ ξ).re
  let dz := (tangentKernel θ Λ ζ ζ).re
  refine ⟨Real.sqrt dx * Real.sqrt dz, fun s hs => ?_⟩
  rw [← hP]
  have hb := tangentKernel_norm_sq_le_diagonal hΛ θ (s • ξ) ζ
  have hd := diagonal_eval_smul θ D hhom hD s ξ
  have hdre : (tangentKernel θ Λ (s • ξ) (s • ξ)).re = s ^ (2 * k) * dx := by
    have hr := congrArg Complex.re hd
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, tangentKernel_diag_im hΛ θ] using hr
  rw [hdre] at hb
  have hb' : ‖tangentKernel θ Λ (s • ξ) ζ‖ ^ 2 ≤
      (Real.sqrt dx * Real.sqrt dz * s ^ k) ^ 2 := by
    calc
      _ ≤ (s ^ (2 * k) * dx) * dz := hb
      _ = _ := by
        rw [show 2 * k = k * 2 by omega, pow_mul]
        dsimp [dx, dz]
        simp only [mul_pow, Real.sq_sqrt (tangentKernel_diag_nonneg hΛ θ ξ),
          Real.sq_sqrt (tangentKernel_diag_nonneg hΛ θ ζ)]
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb'

lemma exists_homogeneous_section {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) (D : MvPolynomial (Fin 3) ℂ) {k : ℕ}
    (hhom : D.IsHomogeneous (2 * k))
    (hD : ∀ ξ, tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * (k : ℝ))) (ζ : Space) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.IsHomogeneous k ∧
      ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) P := by
  obtain ⟨P, hdeg, hP⟩ := exists_polynomial_section_fixed_natural hΛ harm θ k hg ζ
  refine ⟨P, isHomogeneous_of_eval_smul_bound hdeg ?_, hP⟩
  exact section_eval_smul_bound hΛ θ D hhom hD P ζ hP

theorem scalar_harmonic_tangent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ} (hF : TangentData F ℓ)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (lim : ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0) (θ : Mollifier) :
    ∃ m : ℕ, ℓ = m ∧
      (∀ ζ, ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous m ∧
        ∀ ξ, tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) p) ∧
      (∀ ζ, HarmonicOnNhd (fun ξ => tangentKernel θ Λ ξ ζ) Set.univ) ∧
      (∀ (s : ℝ) ξ ζ, tangentKernel θ Λ (s • ξ) (s • ζ) = (s ^ (2 * m) : ℂ) * tangentKernel θ Λ ξ ζ) ∧
      ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) * (tangentKernel θ Λ ξ ξ).re = 1 := by
  have hg := tangentKernel_gauss hF hσ hΛ lim harm θ
  obtain ⟨N, hsec⟩ := exists_polynomial_section hΛ harm θ hg
  choose P hPdeg hP using hsec
  obtain ⟨D, hD⟩ := exists_diagonal_polynomial (θ := θ) (Λ := Λ) (N := N) hΛ P hPdeg
    (fun ξ ζ => hP ζ ξ)
  obtain ⟨n, hn, hDhom⟩ := diagonal_isHomogeneous hΛ harm θ D hD hg
  have hDne := diagonalPolynomial_ne_zero θ D hD hg
  have hreal (x : Space) : (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).im = 0 := by
    rw [← hD]
    exact tangentKernel_diag_im hΛ θ x
  have hnonneg (x : Space) : 0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D).re := by
    rw [← hD]
    exact tangentKernel_diag_nonneg hΛ θ x
  obtain ⟨k, hk⟩ := exists_mul_two_of_homogeneous_nonnegative hDne hDhom hreal hnonneg
  have hl : ℓ = (k : ℝ) := by
    rw [hk] at hn
    norm_num at hn ⊢
    linarith
  have hgk : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * (k : ℝ)) := by
    simpa only [hl] using hg
  have hDhomk : D.IsHomogeneous (2 * k) := by rwa [← hk]
  choose Q hQhom hQ using exists_homogeneous_section hΛ harm θ D hDhomk hD hgk
  have hfirst (s : ℝ) (ξ ζ : Space) : tangentKernel θ Λ (s • ξ) ζ =
      (s : ℂ) ^ k * tangentKernel θ Λ ξ ζ := by
    rw [hQ, hQ]
    have hev := (hQhom ζ).eval_smul (s : ℂ) (fun i => ((ξ i : ℝ) : ℂ))
    convert hev using 1
    apply congrArg (fun v : Fin 3 → ℂ => MvPolynomial.eval v (Q ζ))
    funext i
    simp
  have hsecond (s : ℝ) (ξ ζ : Space) : tangentKernel θ Λ ξ (s • ζ) =
      (s : ℂ) ^ k * tangentKernel θ Λ ξ ζ := by
    calc
      _ = starRingEnd ℂ (tangentKernel θ Λ (s • ζ) ξ) := tangentKernel_herm hΛ θ _ _
      _ = starRingEnd ℂ ((s : ℂ) ^ k * tangentKernel θ Λ ζ ξ) := by rw [hfirst]
      _ = _ := by
        rw [map_mul, tangentKernel_herm hΛ θ ξ ζ]
        simp
  refine ⟨k, hl, (fun ζ => ⟨Q ζ, hQhom ζ, hQ ζ⟩),
    tangentKernel_harmonic_left hΛ harm θ, ?_, ?_⟩
  · intro s ξ ζ
    rw [hfirst, hsecond]
    push_cast
    ring
  · have hone := hg 1 zero_lt_one
    norm_num at hone ⊢
    exact hone

end ThermalCrystals.Ground.HarmonicTangent
