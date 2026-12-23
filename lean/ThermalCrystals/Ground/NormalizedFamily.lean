module

public import ThermalCrystals.CriticalCellSobolev
public import ThermalCrystals.FamilyModulus
public import ThermalCrystals.Ground.NormalizedOrbital
public import ThermalCrystals.Ground.UnitFamily
public import ThermalCrystals.FourierCoefficients

/-!
# Finite families of orbitals normalized by their density

For a finite family of scaled eigenfunctions `φ` of `h_v` with density `d = ∑ |φ|²`, the family
`u = φ / √d` is a field of unit vectors. The quartic term from this constraint bounds
`∫ (∑ |Du|²)²`, and then `v - Δd / (4d)` in `L³`, by the size of `d`, `1/d`, `Δd`, the third
moment of the eigenvalues and the bottom of the spectrum of `h_v(0)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate RealInnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open ThermalCrystals.Quotient

variable {ι : Type*} [Fintype ι]

private def vec (f : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 f

private theorem vec_norm (f : ι → ℂ) : ‖vec f‖ ^ 2 = ∑ c, ‖f c‖ ^ 2 := EuclideanSpace.norm_sq_eq _

attribute [local instance] InnerProductSpace.rclikeToReal

private theorem vec_inner (f g : ι → ℂ) : ⟪vec f, vec g⟫ = ∑ c, (conj (f c) * g c).re := by
  rw [real_inner_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec, dotProduct, mul_comm]

/-- Pointwise estimates for a field of unit vectors, written in components. -/
theorem family_pointwise {U W : ι → ℂ} {Ψ : ι → Fin 3 → ℂ} {Ξ : ι → Fin 3 → Fin 3 → ℂ}
    (h₀ : ∑ c, ‖U c‖ ^ 2 = 1) (h₁ : ∀ i, ∑ c, (conj (U c) * Ψ c i).re = 0)
    (h₂ : ∀ i j, ∑ c, (conj (U c) * Ξ c i j).re = -∑ c, (conj (Ψ c i) * Ψ c j).re)
    {w : ℝ} {ρ : Fin 3 → ℝ}
    (hL : ∀ c, ∑ i, Ξ c i i = (2 * w : ℝ) * U c - 2 * W c - 2 * ∑ i, (ρ i : ℂ) * Ψ c i) :
    2 * w = 2 * ∑ c, (conj (U c) * W c).re - ∑ i, ∑ c, ‖Ψ c i‖ ^ 2 ∧
    ∑ c, ‖∑ i, Ξ c i i‖ ^ 2 ≤ (∑ i, ∑ c, ‖Ψ c i‖ ^ 2) ^ 2 + 8 * ∑ c, ‖W c‖ ^ 2 +
      8 * ((∑ i, ρ i ^ 2) * ∑ i, ∑ c, ‖Ψ c i‖ ^ 2) ∧
    ∀ {a : ℝ}, 0 < a → ∑ i, ∑ c, ‖Ψ c i‖ ^ 2 ≤ a ^ 2 → ∀ {g : Fin 3 → ℝ},
      (∀ j, a * g j = ∑ i, ∑ c, (conj (Ψ c i) * Ξ c i j).re) →
      ∑ j, g j ^ 2 + (∑ i, ∑ c, ‖Ψ c i‖ ^ 2) ^ 2 / 3 ≤ ∑ i, ∑ j, ∑ c, ‖Ξ c i j‖ ^ 2 := by
  have hU : ‖vec U‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, vec_norm, h₀, one_pow]
  have g₁ (i) : ⟪vec U, vec fun c => Ψ c i⟫ = 0 := by rw [vec_inner, h₁]
  have g₂ (i j) : ⟪vec U, vec fun c => Ξ c i j⟫ = -⟪vec fun c => Ψ c i, vec fun c => Ψ c j⟫ := by
    rw [vec_inner, vec_inner, h₂]
  have hs : ∑ i, vec (fun c => Ξ c i i) = vec fun c => ∑ i, Ξ c i i := by
    ext c
    simp [vec, Fin.sum_univ_three]
  have hL' : ∑ i, vec (fun c => Ξ c i i) =
      (2 * w) • vec U - (2 : ℝ) • vec W - (2 : ℝ) • ∑ i, ρ i • vec fun c => Ψ c i := by
    rw [hs]
    ext c
    simp only [vec, hL, Fin.sum_univ_three]
    simp [mul_add]
  have h := unit_laplacian hU g₁ g₂ hL'
  simp only [vec_inner, vec_norm, hs] at h
  refine ⟨h.1, h.2, fun ha hs g hg => ?_⟩
  have h := unit_hessian_lower hU g₁ g₂ ha (by simpa only [vec_norm] using hs)
    (g := g) (by simpa only [vec_inner] using hg)
  simpa only [vec_norm] using h

/-- First derivatives of a family with `∑ |u|² = 1`. -/
theorem unit_family_derivatives {L : Lattice} {κ : ι → Fin 3 → ℝ} {u : ι → Cell → ℂ}
    (hu : ∀ c, MemH1 (u c)) (hΨ : ∀ c i, MemH1 (covGrad L (κ c) (hu c) i))
    (h1 : ∀ᵐ x ∂μcell, ∑ c, ‖u c x‖ ^ 2 = 1) : ∀ᵐ x ∂μcell,
      (∀ i, ∑ c, (conj (u c x) * covGrad L (κ c) (hu c) i x).re = 0) ∧
      ∀ i j, ∑ c, (conj (u c x) * covGrad L (κ c) (hΨ c i) j x).re =
        -∑ c, (conj (covGrad L (κ c) (hu c) i x) * covGrad L (κ c) (hu c) j x).re := by
  have hn (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hc (z w : ℂ) : (conj z * w).re = (conj w * z).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have d₁ (i) : ∀ᵐ x ∂μcell, ∑ c, (conj (u c x) * covGrad L (κ c) (hu c) i x).re = 0 := by
    have h := WeakDeriv.sum Finset.univ fun c _ =>
      (WeakDeriv.of_covGrad (L := L) (κ := κ c) (hu c) i).re_inner
        (WeakDeriv.of_covGrad (hu c) i) (hu c).1 (hu c).1 (Lp.memLp _) (Lp.memLp _)
    have h' := (h.congr (g := fun _ => 1) (h1.mono fun x hx => ?_) .rfl).unique
      (WeakDeriv.const (1 : ℂ))
    · filter_upwards [h'] with x hx
      have := congrArg Complex.re hx
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re, Finset.sum_add_distrib] at this
      simp only [hc (covGrad L _ _ i x)] at this
      linarith
    · simp only [hn]
      exact_mod_cast hx
  have d₂ (i j) : ∀ᵐ x ∂μcell, ∑ c, (conj (u c x) * covGrad L (κ c) (hΨ c i) j x).re =
      -∑ c, (conj (covGrad L (κ c) (hu c) i x) * covGrad L (κ c) (hu c) j x).re := by
    have h := WeakDeriv.sum Finset.univ fun c _ =>
      (WeakDeriv.of_covGrad (L := L) (κ := κ c) (hu c) j).re_inner
        (WeakDeriv.of_covGrad (hΨ c i) j) (hu c).1 (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    have h' := (h.congr (g := fun _ => 0) ((d₁ i).mono fun x hx => ?_) .rfl).unique
      (WeakDeriv.const (0 : ℂ))
    · filter_upwards [h'] with x hx
      have := congrArg Complex.re hx
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re, Finset.sum_add_distrib] at this
      simp only [hc (covGrad L _ _ j x)] at this
      linarith
    · simp only [← Complex.ofReal_sum, hx, Complex.ofReal_zero]
  filter_upwards [ae_all_iff.mpr d₁, ae_all_iff.mpr fun i => ae_all_iff.mpr (d₂ i)] with x a b
  exact ⟨a, b⟩

/-- The Hessian and the Laplacian have the same `L²` norm. -/
theorem integral_hessian_sq {L : Lattice} {κ : Fin 3 → ℝ} {u : Cell → ℂ} (hu : MemH1 u)
    (hΨ : ∀ i, MemH1 (covGrad L κ hu i)) :
    ∑ i, ∑ j, ∫ x, ‖covGrad L κ (hΨ i) j x‖ ^ 2 ∂μcell =
      ∫ x, ‖∑ i, covGrad L κ (hΨ i) i x‖ ^ 2 ∂μcell := by
  have h1 := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun j (_ : j ∈ Finset.univ) =>
    parseval (Lp.memLp (covGrad L κ (hΨ i) j))
  have h2 := parseval (memLp_finsetSum Finset.univ fun i _ => Lp.memLp (covGrad L κ (hΨ i) i))
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [coeff_finsetSum _ fun i _ => (Lp.memLp _).integrable one_le_two]
  have he : ∑ i, Complex.I * (L.momentum κ n i : ℂ) * coeff (covGrad L κ hu i) n =
      ((-∑ i, L.momentum κ n i ^ 2 : ℝ) : ℂ) * coeff u n := by
    simp only [coeff_covGrad, Fin.sum_univ_three]
    push_cast
    linear_combination ((L.momentum κ n 0 : ℂ) ^ 2 + (L.momentum κ n 1 : ℂ) ^ 2 +
      (L.momentum κ n 2 : ℂ) ^ 2) * coeff u n * Complex.I_sq
  simp only [coeff_covGrad] at he ⊢
  rw [he]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Fin.sum_univ_three]
  ring

/-- The `L⁶` norm of a function through the energy of its gradient in the fibre zero. -/
theorem modulus_sobolev (L : Lattice) : ∃ C > (0 : ℝ), ∀ {f : Cell → ℂ} (hf : MemH1 f),
    MemLp f 6 μcell ∧ ∫ x, ‖f x‖ ^ 6 ∂μcell ≤
      C * (∫ x, ‖f x‖ ^ 2 ∂μcell + ∑ i, ∫ x, ‖covGrad L 0 hf i x‖ ^ 2 ∂μcell) ^ 3 := by
  obtain ⟨S, hS, h⟩ := fourier_h1_lpNorm_six
  have hk := kinCoercConst_pos L
  let c := 7 + 1 / kinCoercConst L
  have hc : 0 < c := by positivity
  refine ⟨S ^ 6 * c ^ 3, by positivity, fun {f} hf => ⟨(h f hf).1, ?_⟩⟩
  set E := ∫ x, ‖f x‖ ^ 2 ∂μcell + ∑ i, ∫ x, ‖covGrad L 0 hf i x‖ ^ 2 ∂μcell
  have h1 := parseval hf.1
  have h2 := hasSum_sum fun i (_ : i ∈ Finset.univ) => parseval (Lp.memLp (covGrad L 0 hf i))
  have h3 : ∑' n : Fin 3 → ℤ, (1 + ∑ i, (n i : ℝ) ^ 2) * ‖coeff f n‖ ^ 2 ≤ c * E := by
    refine hasSum_le (fun n => ?_) hf.2.hasSum ((h1.add h2).mul_left c)
    have h4 := kin_ge_of_mem_BZ L (κ := 0) (by simp [BZ, Set.mem_pi]) n
    have h5 : ∑ i, (n i : ℝ) ^ 2 ≤ 6 + L.kin 0 n / kinCoercConst L := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hk]
      linarith
    have h6 : ∑ i, ‖coeff (covGrad L 0 hf i) n‖ ^ 2 = 2 * L.kin 0 n * ‖coeff f n‖ ^ 2 := by
      simp only [coeff_covGrad, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, Lattice.kin, Fin.sum_univ_three]
      ring
    have h7 : 0 ≤ L.kin 0 n := by unfold Lattice.kin; positivity
    rw [h6, ← one_add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h8 : c * (1 + 2 * L.kin 0 n) = 7 + 1 / kinCoercConst L + 14 * L.kin 0 n +
      2 * (L.kin 0 n / kinCoercConst L) := by simp only [c]; ring
    have h9 : 0 ≤ L.kin 0 n / kinCoercConst L := by positivity
    have h10 : 0 ≤ 1 / kinCoercConst L := by positivity
    rw [h8]
    linarith
  have hE : 0 ≤ E := by positivity
  have h4 : ∫ x, ‖f x‖ ^ 6 ∂μcell = lpNorm f 6 μcell ^ 6 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1.aestronglyMeasurable]
    have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (6 : ℕ) ∂μcell := by positivity
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  rw [h4]
  calc lpNorm f 6 μcell ^ 6 ≤ (S * √(c * E)) ^ 6 := by
        gcongr
        · exact lpNorm_nonneg
        · exact (h f hf).2.trans (by gcongr)
    _ = S ^ 6 * c ^ 3 * E ^ 3 := by
        rw [mul_pow, show (√(c * E)) ^ 6 = ((√(c * E)) ^ 2) ^ 3 by ring, Real.sq_sqrt (by positivity)]
        ring

/-- Jensen's inequality for the eigenvalues in a unit vector. -/
theorem weighted_moments {ι : Type*} [Fintype ι] {e p : ι → ℝ} (hp : ∀ c, 0 ≤ p c)
    (h1 : ∑ c, p c = 1) :
    (∑ c, e c * p c) ^ 2 ≤ ∑ c, e c ^ 2 * p c ∧
    ∑ c, e c ^ 2 * p c ≤ ∑ c, (1 + |e c|) ^ 3 * p c ∧
    |∑ c, e c * p c| ^ 3 ≤ ∑ c, (1 + |e c|) ^ 3 * p c := by
  have ha : |∑ c, e c * p c| ≤ ∑ c, p c * |e c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_of_nonneg (hp c), mul_comm]
  have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ p (fun c => |e c|)
    (fun c _ => hp c) h1 fun c _ => abs_nonneg _
  refine ⟨?_, Finset.sum_le_sum fun c _ => ?_, ?_⟩
  · rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans ((hj 2).trans_eq ?_)
    simp only [sq_abs, mul_comm]
  · refine mul_le_mul_of_nonneg_right ?_ (hp c)
    rw [← sq_abs]
    nlinarith [abs_nonneg (e c), pow_nonneg (abs_nonneg (e c)) 3, sq_nonneg |e c|]
  · refine (pow_le_pow_left₀ (abs_nonneg _) ha 3).trans ((hj 3).trans ?_)
    refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hp c)
    gcongr
    linarith

end ThermalCrystals.Ground
