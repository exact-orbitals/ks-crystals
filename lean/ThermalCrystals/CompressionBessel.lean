module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Bessel's inequality for the eigenvectors of a compressed quadratic form. -/

@[expose] public noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Compression

variable {K H ι κ : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace K] [CompleteSpace H] in
private lemma compressed_self_summable (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ) (hμ : ∀ k, 0 < μ k)
    (hBd : ∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (k : κ) :
    Summable fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 := by
  have hc : Summable (fun n => ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) := by
    by_contra h
    have hz := hBd k
    rw [tsum_eq_zero_of_not_summable h] at hz
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hμ k)) hz.symm
  apply Complex.summable_ofReal.mp
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.conj_mul'] using hc

omit [CompleteSpace K] [CompleteSpace H] in
private lemma compressed_cross_summable (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (ha : ∀ n, 0 < a n) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ)
    (hμ : ∀ k, 0 < μ k)
    (hBd : ∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (k l : κ) :
    Summable (fun n => ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))) := by
  apply Summable.of_norm_bounded
    (g := fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 +
      (a n)⁻¹ * ‖inner ℂ (E n) (V (φ l))‖ ^ 2)
    ((compressed_self_summable V E a φ μ hμ hBd k).add
      (compressed_self_summable V E a φ μ hμ hBd l))
  intro n
  have hw : 0 ≤ (a n)⁻¹ := (inv_pos.mpr (ha n)).le
  simp [abs_of_pos (ha n), norm_inner_symm]
  have h : ‖inner ℂ (E n) (V (φ k))‖ * ‖inner ℂ (E n) (V (φ l))‖ ≤
      ‖inner ℂ (E n) (V (φ k))‖ ^ 2 + ‖inner ℂ (E n) (V (φ l))‖ ^ 2 := by
    nlinarith [sq_nonneg (‖inner ℂ (E n) (V (φ k))‖ -
      ‖inner ℂ (E n) (V (φ l))‖)]
  calc
    (a n)⁻¹ * (‖inner ℂ (E n) (V (φ k))‖ * ‖inner ℂ (E n) (V (φ l))‖) ≤
        (a n)⁻¹ * (‖inner ℂ (E n) (V (φ k))‖ ^ 2 +
          ‖inner ℂ (E n) (V (φ l))‖ ^ 2) := mul_le_mul_of_nonneg_left h hw
    _ = (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 +
        (a n)⁻¹ * ‖inner ℂ (E n) (V (φ l))‖ ^ 2 := by ring

omit [CompleteSpace K] [CompleteSpace H] in
private lemma compressed_finite_sum (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (ha : ∀ n, 0 < a n) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ)
    (hμ : ∀ k, 0 < μ k)
    (hBd : ∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (hBo : ∀ k k', k ≠ k' → (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k')))) = 0)
    (F : Finset κ) (z : κ → ℂ) :
    let g := ∑ k ∈ F, z k • φ k
    Summable (fun n => ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))) ∧
    (∑' n, ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))) =
      ∑ k ∈ F, (μ k : ℂ) * conj (z k) * z k := by
  classical
  dsimp only
  let g := ∑ k ∈ F, z k • φ k
  let C (k l : κ) (n : ι) := ((a n)⁻¹ : ℂ) *
    (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))
  have hC (k l : κ) : Summable (C k l) := compressed_cross_summable V E a ha φ μ hμ hBd k l
  have hCsum (k l : κ) : (∑' n, C k l n) = if k = l then (μ k : ℂ) else 0 := by
    split_ifs with h
    · subst l
      exact hBd k
    · exact hBo k l h
  have hexpand (n : ι) : ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g)) =
      ∑ k ∈ F, ∑ l ∈ F, z k * conj (z l) * C l k n := by
    simp only [g, map_sum, map_smul, inner_sum, inner_smul_right, map_mul, C]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hs : Summable (fun n => ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))) := by
    apply Summable.congr (summable_sum fun k hk => summable_sum fun l hl => (hC l k).mul_left
      (z k * conj (z l)))
    intro n
    exact (hexpand n).symm
  refine ⟨hs, ?_⟩
  calc
    (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))) =
        ∑' n, ∑ k ∈ F, ∑ l ∈ F, z k * conj (z l) * C l k n := tsum_congr hexpand
    _ = ∑ k ∈ F, ∑' n, ∑ l ∈ F, z k * conj (z l) * C l k n := by
      rw [Summable.tsum_finsetSum]
      intro k hk
      exact summable_sum fun l hl => (hC l k).mul_left _
    _ = ∑ k ∈ F, ∑ l ∈ F, ∑' n, z k * conj (z l) * C l k n := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Summable.tsum_finsetSum]
      intro l hl
      exact (hC l k).mul_left _
    _ = ∑ k ∈ F, ∑ l ∈ F, z k * conj (z l) * ∑' n, C l k n := by
      simp only [tsum_mul_left]
    _ = ∑ k ∈ F, (μ k : ℂ) * conj (z k) * z k := by
      simp only [hCsum]
      simp [mul_comm, mul_left_comm]

private lemma ennreal_tsum_sub {α : Type*} (f g : α → ℝ≥0∞)
    (h₁ : ∑' i, g i ≠ ∞) (h₂ : g ≤ f) :
    ∑' i, (f i - g i) = (∑' i, f i) - ∑' i, g i := by
  have h : ∀ i, f i - g i + g i = f i := fun i => tsub_add_cancel_of_le (h₂ i)
  exact ENNReal.eq_sub_of_add_eq h₁ <| by simp only [← tsum_add, h]

private lemma tsum_norm_sq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ι ℂ E) (x : E) :
    (∑' i, ‖inner ℂ (b i) x‖ ^ 2) = ‖x‖ ^ 2 := by
  have hs := b.summable_inner_mul_inner x x
  have h := congrArg Complex.re (b.tsum_inner_mul_inner x x)
  rw [Complex.re_tsum hs] at h
  calc
    (∑' i, ‖inner ℂ (b i) x‖ ^ 2) =
        ∑' i, (inner ℂ x (b i) * inner ℂ (b i) x).re := by
      apply tsum_congr
      intro i
      rw [← inner_conj_symm x (b i), Complex.conj_mul']
      simp only [← Complex.ofReal_pow, Complex.ofReal_re]
    _ = (inner ℂ x x).re := h
    _ = ‖x‖ ^ 2 := (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

omit [CompleteSpace K] [CompleteSpace H] in
/-- **Compression inequality.** `V` embeds `K` isometrically into `H`; `E` is a
Hilbert basis of `H` with weights `a n > 0`; `(φ, μ)` diagonalizes the compressed
form `B(x,y) = Σ_n a_n⁻¹ conj⟨E_n,Vx⟩⟨E_n,Vy⟩`. Then the inverse eigenvalues
weight the coefficients of `f` by at most the `a`-weighted coefficients of `V f`. -/
theorem compression_bessel (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∀ n, 0 < a n) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ) (hμ : ∀ k, 0 < μ k)
    (hBd : ∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (hBo : ∀ k k', k ≠ k' → (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k')))) = 0)
    (f : K) :
    (∑' k, ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2 / μ k)) ≤
      ∑' n, ENNReal.ofReal (a n * ‖inner ℂ (E n) (V f)‖ ^ 2) := by
  classical
  by_cases htop : (∑' n, ENNReal.ofReal (a n * ‖inner ℂ (E n) (V f)‖ ^ 2)) = ∞
  · simp [htop]
  have hR : Summable fun n => a n * ‖inner ℂ (E n) (V f)‖ ^ 2 := by
    have hs := ENNReal.summable_toNNReal_of_tsum_ne_top htop
    have hs' : Summable (fun n => ((ENNReal.ofReal
        (a n * ‖inner ℂ (E n) (V f)‖ ^ 2)).toNNReal : ℝ)) := by
      exact NNReal.summable_coe.mpr hs
    apply hs'.congr
    intro n
    exact ENNReal.toReal_ofReal (mul_nonneg (ha n).le (sq_nonneg _))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk =>
    div_nonneg (sq_nonneg _) (hμ k).le)]
  rw [ENNReal.ofReal_le_iff_le_toReal htop, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (ha _).le (sq_nonneg _))]
  let z : κ → ℂ := fun k => inner ℂ (φ k) f / (μ k : ℂ)
  let g := ∑ k ∈ F, z k • φ k
  let S : ℝ := ∑ k ∈ F, ‖inner ℂ (φ k) f‖ ^ 2 / μ k
  have hz (k : κ) : (μ k : ℂ) * conj (z k) * z k =
      ((‖inner ℂ (φ k) f‖ ^ 2 / μ k : ℝ) : ℂ) := by
    calc
      (μ k : ℂ) * conj (z k) * z k = (μ k : ℂ) * (conj (z k) * z k) := by ring
      _ = (μ k : ℂ) * ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']
        exact congrArg (fun w : ℂ => (μ k : ℂ) * w) (Complex.ofReal_pow ‖z k‖ 2).symm
      _ = ((μ k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((‖inner ℂ (φ k) f‖ ^ 2 / μ k : ℝ) : ℂ) := by
        congr 1
        simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hμ k)]
        field_simp
  have hg : inner ℂ g f = (S : ℂ) := by
    simp only [g, sum_inner, inner_smul_left, S, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (μ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hμ k))
    calc
      conj (z k) * inner ℂ (φ k) f = (μ k : ℂ) * conj (z k) * z k := by
        simp only [z]
        field_simp
      _ = ((‖inner ℂ (φ k) f‖ ^ 2 / μ k : ℝ) : ℂ) := hz k
  obtain ⟨hBg, hB⟩ := compressed_finite_sum V E a ha φ μ hμ hBd hBo F z
  change (∑' n, ((a n)⁻¹ : ℂ) *
    (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))) = _ at hB
  have hBz : (∑' n, ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))) = (S : ℂ) := by
    rw [hB]
    simp only [S, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact hz k
  have hBgReal : Summable fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V g)‖ ^ 2 := by
    apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.conj_mul'] using hBg
  have hBReal : (∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V g)‖ ^ 2) = S := by
    calc
      (∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V g)‖ ^ 2) =
          ∑' n, (((a n)⁻¹ : ℂ) *
            (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))).re := by
        apply tsum_congr
        intro n
        rw [Complex.conj_mul']
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      _ = (∑' n, ((a n)⁻¹ : ℂ) *
          (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V g))).re :=
        (Complex.re_tsum hBg).symm
      _ = S := by rw [hBz]; exact Complex.ofReal_re S
  have hExp : Summable fun n => conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V f) := by
    apply (E.summable_inner_mul_inner (V g) (V f)).congr
    intro n
    rw [← inner_conj_symm (V g) (E n)]
  have hExpSum : (∑' n, (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V f)).re) = S := by
    calc
      (∑' n, (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V f)).re) =
          ∑' n, (inner ℂ (V g) (E n) * inner ℂ (E n) (V f)).re := by
        apply tsum_congr
        intro n
        rw [inner_conj_symm (V g) (E n)]
      _ = (inner ℂ (V g) (V f)).re := by
        rw [← Complex.re_tsum (E.summable_inner_mul_inner (V g) (V f)),
          E.tsum_inner_mul_inner]
      _ = S := by rw [V.inner_map_map, hg]; exact Complex.ofReal_re S
  have hleft : Summable fun n =>
      2 * (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V f)).re := by
    exact (Complex.reCLM.summable hExp).mul_left 2
  have hright : Summable fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V g)‖ ^ 2 +
      a n * ‖inner ℂ (E n) (V f)‖ ^ 2 := hBgReal.add hR
  have hcomp := hleft.tsum_le_tsum (fun n => ?_) hright
  · rw [tsum_mul_left, hExpSum, hBgReal.tsum_add hR, hBReal] at hcomp
    change S ≤ ∑' n, a n * ‖inner ℂ (E n) (V f)‖ ^ 2
    linarith
  · have hw : 0 ≤ (a n)⁻¹ := (inv_pos.mpr (ha n)).le
    have hwa : (a n)⁻¹ * a n = 1 := inv_mul_cancel₀ (ne_of_gt (ha n))
    have hid : (a n)⁻¹ * (‖inner ℂ (E n) (V g)‖ -
        a n * ‖inner ℂ (E n) (V f)‖) ^ 2 =
        (a n)⁻¹ * ‖inner ℂ (E n) (V g)‖ ^ 2 + a n * ‖inner ℂ (E n) (V f)‖ ^ 2 -
          2 * (‖inner ℂ (E n) (V g)‖ * ‖inner ℂ (E n) (V f)‖) := by
      calc
        (a n)⁻¹ * (‖inner ℂ (E n) (V g)‖ - a n * ‖inner ℂ (E n) (V f)‖) ^ 2 =
            (a n)⁻¹ * ‖inner ℂ (E n) (V g)‖ ^ 2 -
              2 * ((a n)⁻¹ * a n) * (‖inner ℂ (E n) (V g)‖ * ‖inner ℂ (E n) (V f)‖) +
              ((a n)⁻¹ * a n) * (a n * ‖inner ℂ (E n) (V f)‖ ^ 2) := by ring
        _ = _ := by rw [hwa]; ring
    have hsq : 0 ≤ (a n)⁻¹ * (‖inner ℂ (E n) (V g)‖ -
        a n * ‖inner ℂ (E n) (V f)‖) ^ 2 := mul_nonneg hw (sq_nonneg _)
    calc
      2 * (conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V f)).re ≤
          2 * ‖conj (inner ℂ (E n) (V g)) * inner ℂ (E n) (V f)‖ := by
        gcongr
        exact Complex.re_le_norm _
      _ = 2 * (‖inner ℂ (E n) (V g)‖ * ‖inner ℂ (E n) (V f)‖) := by
        simp [norm_inner_symm]
      _ ≤ (a n)⁻¹ * ‖inner ℂ (E n) (V g)‖ ^ 2 +
          a n * ‖inner ℂ (E n) (V f)‖ ^ 2 := by
        rw [hid] at hsq
        linarith

/-- The same inequality for `a - 1` and `μ⁻¹ - 1`, by Parseval's identity. -/
theorem compression_bessel_sub (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∀ n, 1 ≤ a n) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ) (hμ : ∀ k, 0 < μ k ∧ μ k ≤ 1)
    (hBd : ∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (hBo : ∀ k k', k ≠ k' → (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k')))) = 0)
    (f : K) :
    (∑' k, ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2 * ((μ k)⁻¹ - 1))) ≤
      ∑' n, ENNReal.ofReal ((a n - 1) * ‖inner ℂ (E n) (V f)‖ ^ 2) := by
  have ha0 : ∀ n, 0 < a n := fun n => zero_lt_one.trans_le (ha n)
  have hmain := compression_bessel V E a ha0 φ μ (fun k => (hμ k).1) hBd hBo f
  have hφ : Summable fun k => ‖inner ℂ (φ k) f‖ ^ 2 := φ.orthonormal.inner_products_summable f
  have hE : Summable fun n => ‖inner ℂ (E n) (V f)‖ ^ 2 := E.orthonormal.inner_products_summable (V f)
  have hφtop : (∑' k, ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2)) ≠ ∞ := hφ.tsum_ofReal_ne_top
  have hEtop : (∑' n, ENNReal.ofReal (‖inner ℂ (E n) (V f)‖ ^ 2)) ≠ ∞ := hE.tsum_ofReal_ne_top
  have hparseval : (∑' k, ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2)) =
      ∑' n, ENNReal.ofReal (‖inner ℂ (E n) (V f)‖ ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hφ,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hE,
      tsum_norm_sq_inner φ f, tsum_norm_sq_inner E (V f), V.norm_map]
  have hleft (k : κ) : ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2 * ((μ k)⁻¹ - 1)) =
      ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2 / μ k) -
        ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2) := by
    rw [show ‖inner ℂ (φ k) f‖ ^ 2 * ((μ k)⁻¹ - 1) =
      ‖inner ℂ (φ k) f‖ ^ 2 / μ k - ‖inner ℂ (φ k) f‖ ^ 2 by ring,
      ENNReal.ofReal_sub _ (by positivity)]
  have hright (n : ι) : ENNReal.ofReal ((a n - 1) * ‖inner ℂ (E n) (V f)‖ ^ 2) =
      ENNReal.ofReal (a n * ‖inner ℂ (E n) (V f)‖ ^ 2) -
        ENNReal.ofReal (‖inner ℂ (E n) (V f)‖ ^ 2) := by
    rw [show (a n - 1) * ‖inner ℂ (E n) (V f)‖ ^ 2 =
      a n * ‖inner ℂ (E n) (V f)‖ ^ 2 - ‖inner ℂ (E n) (V f)‖ ^ 2 by ring,
      ENNReal.ofReal_sub _ (by positivity)]
  rw [tsum_congr hleft, ennreal_tsum_sub _ _ hφtop]
  · rw [tsum_congr hright, ennreal_tsum_sub _ _ hEtop]
    · rw [← hparseval]
      exact tsub_le_tsub hmain le_rfl
    · intro n
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha n) (sq_nonneg _)
  · intro k
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (hμ k).1).2
    nlinarith [mul_le_mul_of_nonneg_left (hμ k).2 (sq_nonneg ‖inner ℂ (φ k) f‖)]

end ThermalCrystals.Compression
