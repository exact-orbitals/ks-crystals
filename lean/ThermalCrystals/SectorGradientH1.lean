import ThermalCrystals.GibbsLocalKinetic

/-!
# The strong translation derivative on the physical H¹ domain

`sectorGradient` is the L² derivative at zero of the physical translations of
one Cartesian coordinate of one electron (a `deriv`, hence zero when the
translation curve is not differentiable). `hardySectorGradient` is the Fourier
gradient with multiplier `i p`. On smooth vectors the two agree
(`WardPilot.first_eq_sectorGradient`). This file proves that they agree on
the whole H¹ domain: the translation curve of an H¹ vector is differentiable
at zero, with the Fourier gradient as derivative.

The proof is the Fourier one. The coefficient of the remainder
`T_t f - f - t ∂f` is `(e^{iωt} - 1 - iωt) f̂`; divided by `t` it is bounded by
`2|ω| |f̂|`, which is square summable on H¹, and it tends to zero pointwise.
Dominated convergence for series closes the argument.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.PhysicalBoundary

variable {N : ℕ}

private theorem axisPhase_eq (S : Lattice) (n : SectorFreq N) (i : Fin N) (j : Fin 3) (t : ℝ) :
    sectorPhase S n (sectorAxis i j t) =
      Complex.exp (Complex.I * ((S.momentum 0 (n i) j * t : ℝ) : ℂ)) := by
  rw [sectorPhase_axis, Uniqueness.lift_mFourier_exp]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp; ring
  · intro k _ hk
    simp [hk]
  · simp

/-- The scalar remainder of the phase. -/
private theorem phase_remainder_bound (ω t : ℝ) :
    ‖Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) - 1 - (t : ℂ) * (Complex.I * (ω : ℂ))‖ ≤
      2 * |ω| * |t| := by
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ω * t)
  have h2 : ‖(t : ℂ) * (Complex.I * (ω : ℂ))‖ = |ω| * |t| := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; ring
  calc _ ≤ ‖Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) - 1‖ + ‖(t : ℂ) * (Complex.I * (ω : ℂ))‖ :=
        norm_sub_le _ _
    _ ≤ |ω * t| + |ω| * |t| := by rw [h2]; exact add_le_add (by simpa using h1) le_rfl
    _ = 2 * |ω| * |t| := by rw [abs_mul]; ring

private theorem phase_remainder_small (ω t : ℝ) (h : |ω * t| ≤ 1) :
    ‖Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) - 1 - (t : ℂ) * (Complex.I * (ω : ℂ))‖ ≤
      (ω * t) ^ 2 := by
  have hx : ‖Complex.I * ((ω * t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact h
  have e : (t : ℂ) * (Complex.I * (ω : ℂ)) = Complex.I * ((ω * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine (Complex.norm_exp_sub_one_sub_id_le hx).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The translation curve of an H¹ vector is differentiable**, with the
Fourier gradient as derivative at zero. -/
theorem hasDerivAt_sectorTranslate (S : Lattice) (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f)
    (i : Fin N) (j : Fin 3) :
    HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) f) (hardySectorGradient S f i j) 0 := by
  classical
  let D := hardySectorGradient S f i j
  let F := fun t : ℝ => sectorTranslate S (sectorAxis i j t) f
  let ω := fun n : SectorFreq N => S.momentum 0 (n i) j
  have F0 : F 0 = f := by
    apply sector_ext_coeff
    intro s n
    simp only [F, sectorCoeff_translate, axisPhase_eq, mul_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_mul]
  -- coefficients of the remainder
  let e := fun (t : ℝ) (n : SectorFreq N) =>
    Complex.exp (Complex.I * ((ω n * t : ℝ) : ℂ)) - 1 - (t : ℂ) * (Complex.I * (ω n : ℂ))
  have coeff (t : ℝ) (s : SectorSpin N) (n : SectorFreq N) :
      sectorCoeff S (F t - F 0 - t • D) s n = e t n * sectorCoeff S f s n := by
    rw [F0]
    have hD := sectorCoeff_hardySectorGradient S f hf i j s n
    have ht := sectorCoeff_translate S (sectorAxis i j t) f s n
    rw [show (t • D) = (t:ℂ) • D from (Complex.coe_smul t D).symm]
    simp only [D, F, sectorCoeff, inner_sub_right, inner_smul_right] at hD ht ⊢
    rw [ht, hD, axisPhase_eq]
    simp only [e, sectorGradFactor]
    push_cast
    ring
  -- the squared remainder as a double series
  let g := fun (t : ℝ) (s : SectorSpin N) (n : SectorFreq N) =>
    (|t|⁻¹) ^ 2 * (‖e t n‖ ^ 2 * ‖sectorCoeff S f s n‖ ^ 2)
  have sq_eq (t : ℝ) : (|t|⁻¹ * ‖F t - F 0 - t • D‖) ^ 2 = ∑ s, ∑' n, g t s n := by
    have h := PhysicalBoundary.sector_norm_sq_hasSum S (F t - F 0 - t • D)
    simp only [coeff, norm_mul, mul_pow] at h
    have hs := h.summable
    rw [mul_pow, ← h.tsum_eq, hs.tsum_prod' (fun s => hs.prod_factor s), tsum_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← tsum_mul_left]
  -- domination and pointwise limits
  have bound (t : ℝ) (s : SectorSpin N) (n : SectorFreq N) :
      ‖g t s n‖ ≤ 4 * ((1 + 2 * sectorSymbol S n) * ‖sectorCoeff S f s n‖ ^ 2) := by
    have hg : 0 ≤ g t s n := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hg]
    have hω : (ω n) ^ 2 ≤ 1 + 2 * sectorSymbol S n := by
      have h := sectorGradFactor_normSq_le S i j n
      simpa [sectorGradFactor, norm_mul, Complex.norm_I, Complex.norm_real, sq_abs] using h
    by_cases ht : t = 0
    · simp only [g, ht, abs_zero, inv_zero]; simp; have := sectorSymbol_nonneg S n; positivity
    have hpos : 0 < |t| := abs_pos.mpr ht
    have he : ‖e t n‖ ≤ 2 * |ω n| * |t| := phase_remainder_bound (ω n) t
    have he2 : (|t|⁻¹) ^ 2 * ‖e t n‖ ^ 2 ≤ 4 * (ω n) ^ 2 := by
      have h0 : 0 ≤ ‖e t n‖ := norm_nonneg _
      have : ‖e t n‖ ^ 2 ≤ (2 * |ω n| * |t|) ^ 2 := pow_le_pow_left₀ h0 he 2
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
      calc ‖e t n‖ ^ 2 ≤ (2 * |ω n| * |t|) ^ 2 := this
        _ = |t| ^ 2 * (4 * ω n ^ 2) := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    calc g t s n = ((|t|⁻¹) ^ 2 * ‖e t n‖ ^ 2) * ‖sectorCoeff S f s n‖ ^ 2 := by
          simp only [g]; ring
      _ ≤ (4 * (ω n) ^ 2) * ‖sectorCoeff S f s n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right he2 (sq_nonneg _)
      _ ≤ 4 * ((1 + 2 * sectorSymbol S n) * ‖sectorCoeff S f s n‖ ^ 2) := by
          rw [mul_assoc]; gcongr
  have limit (s : SectorSpin N) (n : SectorFreq N) : Tendsto (fun t => g t s n) (𝓝 0) (𝓝 0) := by
    -- |g| ≤ ω⁴ t² |f̂|² for small t
    have hlim : Tendsto (fun t : ℝ => (ω n) ^ 4 * t ^ 2 * ‖sectorCoeff S f s n‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => (ω n) ^ 4 * t ^ 2 * ‖sectorCoeff S f s n‖ ^ 2) := by fun_prop
      simpa using this.tendsto 0
    have small : ∀ᶠ t in 𝓝 (0:ℝ), |ω n * t| ≤ 1 := by
      have : Continuous (fun t : ℝ => |ω n * t|) := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, abs_zero] at h
      exact h.eventually (ge_mem_nhds zero_lt_one)
    refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ hlim
    filter_upwards [small] with t ht
    by_cases ht0 : t = 0
    · simp only [g, ht0, abs_zero, inv_zero]; simp
    have he := phase_remainder_small (ω n) t ht
    have hpos : 0 < |t| := abs_pos.mpr ht0
    have h0 : 0 ≤ ‖e t n‖ := norm_nonneg _
    have he2 : ‖e t n‖ ^ 2 ≤ ((ω n * t) ^ 2) ^ 2 := pow_le_pow_left₀ h0 he 2
    calc g t s n = ((|t|⁻¹) ^ 2 * ‖e t n‖ ^ 2) * ‖sectorCoeff S f s n‖ ^ 2 := by simp only [g]; ring
      _ ≤ ((|t|⁻¹) ^ 2 * ((ω n * t) ^ 2) ^ 2) * ‖sectorCoeff S f s n‖ ^ 2 := by gcongr
      _ = (ω n) ^ 4 * t ^ 2 * ‖sectorCoeff S f s n‖ ^ 2 := by
          rw [inv_pow, sq_abs]
          field_simp
  have sq_lim : Tendsto (fun t => (|t|⁻¹ * ‖F t - F 0 - t • D‖) ^ 2) (𝓝 0) (𝓝 0) := by
    simp_rw [sq_eq]
    have each (s : SectorSpin N) : Tendsto (fun t => ∑' n, g t s n) (𝓝 0) (𝓝 0) := by
      have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0:ℝ)) (f := fun t n => g t s n)
        (g := fun _ => (0:ℝ)) ((hf s).mul_left 4) (fun n => limit s n)
        (Eventually.of_forall fun t n => bound t s n)
      simpa using h
    simpa using tendsto_finsetSum (Finset.univ : Finset (SectorSpin N)) fun s _ => each s
  have lim : Tendsto (fun t => |t|⁻¹ * ‖F t - F 0 - t • D‖) (𝓝 0) (𝓝 0) := by
    have h := sq_lim.sqrt
    simp only [Real.sqrt_zero] at h
    refine h.congr fun t => ?_
    rw [Real.sqrt_sq (by positivity)]
  rw [hasDerivAt_iff_tendsto]
  simpa only [sub_zero, Real.norm_eq_abs] using lim

/-- **On H¹ the strong translation derivative is the Fourier gradient.** -/
theorem sectorGradient_eq_hardySectorGradient (S : Lattice) (f : SpaceSpinL2 S N)
    (hf : sectorMemH1 S f) (i : Fin N) (j : Fin 3) :
    sectorGradient S f i j = hardySectorGradient S f i j :=
  (hasDerivAt_sectorTranslate S f hf i j).deriv

end ThermalCrystals.PhysicalBoundary
