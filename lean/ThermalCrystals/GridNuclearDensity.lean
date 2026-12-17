import ThermalCrystals.GridSpectralState
import ThermalCrystals.GridWeightedVariation
import ThermalCrystals.OperatorLayerBasic

/-!
# Density of the spectral Fourier witness

Bounded multiplication tests identify the spectral density with the prescribed
profile. The trace rearrangements below carry their summability proofs explicitly.
-/

open MeasureTheory Filter Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace ThermalCrystals.GridMinimizer

/-- Parseval in the arbitrary complete basis used for a trace test. -/
theorem hilbertBasis_tsum_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ CellHilbert)
    (f : CellHilbert) : (∑' i, ‖inner ℂ (b i) f‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr f)
  have h' : ‖b.repr f‖ ^ 2 = ∑' i, ‖b.repr f i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [b.repr.norm_map] at h'
  simpa only [b.repr_apply_apply] using h'.symm

/-- A bounded symmetric multiplication test can be moved across the inner product. -/
theorem rootMultiplier_inner (τ : Cell → ℝ) (hτm : AEStronglyMeasurable τ μcell)
    (N : ℝ) (hN : ∀ θ, τ θ ≤ N) (f g : CellHilbert) :
    inner ℂ f (rootMultiplier τ hτm N hN g) =
      inner ℂ (rootMultiplier τ hτm N hN f) g := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rootMultiplier_coe τ hτm N hN f,
    rootMultiplier_coe τ hτm N hN g] with θ hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, conj_ofReal]
  ring

theorem bounded_nuclear_summable (q : ℕ → ℝ) (v : ℕ → CellHilbert)
    (hq : ∀ i, 0 ≤ q i) (hs : Summable (fun i => q i * ‖v i‖ ^ 2))
    (B : CellHilbert → CellHilbert) {C : ℝ} (hbound : ∀ f, ‖B f‖ ≤ C * ‖f‖) :
    Summable (fun i => q i * ‖B (v i)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hq i) (sq_nonneg _))
    (fun i => ?_) (hs.mul_left (C ^ 2))
  have hp := pow_le_pow_left₀ (norm_nonneg (B (v i))) (hbound (v i)) 2
  have hm := mul_le_mul_of_nonneg_left hp (hq i)
  simpa only [mul_pow, mul_left_comm] using hm

/-- Absolute nuclear trace rearrangement for a bounded symmetric test. The output
includes summability of the trace diagonal, not just an equality of real junk sums. -/
theorem nuclear_gram_trace {ι : Type*} (b : HilbertBasis ι ℂ CellHilbert)
    (q : ℕ → ℝ) (v : ℕ → CellHilbert) (hq : ∀ i, 0 ≤ q i)
    (hs : Summable (fun i => q i * ‖v i‖ ^ 2)) (B : CellHilbert → CellHilbert)
    (hB : ∀ f g, inner ℂ f (B g) = inner ℂ (B f) g)
    {C : ℝ} (hbound : ∀ f, ‖B f‖ ≤ C * ‖f‖) :
    Summable (fun j => ∑' i, q i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) ∧
      (∑' j, ∑' i, q i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) =
        ∑' i, q i * ‖B (v i)‖ ^ 2 := by
  have hrow (i : ℕ) : Summable (fun j => q i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) := by
    simpa only [hB, norm_inner_symm] using
      (b.orthonormal.inner_products_summable (B (v i))).mul_left (q i)
  have heq (i : ℕ) : (∑' j, q i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) =
      q i * ‖B (v i)‖ ^ 2 := by
    rw [tsum_mul_left]
    congr 1
    calc
      _ = ∑' j, ‖inner ℂ (b j) (B (v i))‖ ^ 2 := by
        apply tsum_congr
        intro j
        rw [hB, norm_inner_symm]
      _ = _ := hilbertBasis_tsum_inner_sq b (B (v i))
  have hsum := bounded_nuclear_summable q v hq hs B hbound
  have hprod : Summable (fun x : ℕ × ι => q x.1 * ‖inner ℂ (v x.1) (B (b x.2))‖ ^ 2) :=
    (summable_prod_of_nonneg (fun x => mul_nonneg (hq x.1) (sq_nonneg _))).mpr
      ⟨hrow, by simpa only [heq] using hsum⟩
  refine ⟨hprod.prod_symm.prod, ?_⟩
  have hcomm := Summable.tsum_comm
    (f := fun (i : ℕ) (j : ι) => q i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) hprod
  exact hcomm.trans (tsum_congr heq)

theorem sandwichOperator_quadratic (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) (f : CellHilbert) :
    (inner ℂ f (sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM) f)).re =
      ∑' i, p.w i * ‖inner ℂ (featureVector σ (densityFeature_memLp hσm hM) i) f‖ ^ 2 := by
  have hroot := root_mul_memLp hσm hM (Lp.memLp f)
  rw [sandwichOperator_inner p hσ0 (densityFeature_memLp hσm hM) f hroot, Complex.ofReal_re]
  apply tsum_congr
  intro i
  rw [inner_featureVector _ f hroot i]

/-- Every bounded nonnegative multiplication test has the prescribed trace. -/
theorem sandwich_weighted_norm_trace (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) (γ : DensityMatrix)
    (he : γ.operator = sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM))
    (τ : Cell → ℝ) (hτ0 : ∀ θ, 0 ≤ τ θ) (hτm : AEStronglyMeasurable τ μcell)
    (N : ℝ) (hN : ∀ θ, τ θ ≤ N) :
    Summable (fun i => γ.n i * ‖rootMultiplier τ hτm N hN (γ.vector i)‖ ^ 2) ∧
      (∑' i, γ.n i * ‖rootMultiplier τ hτm N hN (γ.vector i)‖ ^ 2) =
        ∫ θ, τ θ * σ θ ∂μcell := by
  let b : HilbertBasis (Fin 3 → ℤ) ℂ CellHilbert := UnitAddTorus.mFourierBasis (d := Fin 3)
  let B := rootMultiplier τ hτm N hN
  let hσ := densityFeature_memLp hσm hM
  let v := featureVector σ hσ
  have hγs : Summable (fun i => γ.n i * ‖γ.vector i‖ ^ 2) := by
    simpa only [γ.vector_norm, one_pow, mul_one] using γ.trace_summable
  have hvs : Summable (fun i => p.w i * ‖v i‖ ^ 2) := by
    simpa only [v, featureVector_norm_sq hσ0 hσ] using
      p.hasSum_one.summable.mul_right (∫ θ, σ θ ∂μcell)
  have hγ := nuclear_gram_trace b γ.n γ.vector γ.occ_nonneg hγs B
    (rootMultiplier_inner τ hτm N hN) (rootMultiplier_norm_le τ hτm N hN)
  have hv := nuclear_gram_trace b p.w v p.nonneg hvs B
    (rootMultiplier_inner τ hτm N hN) (rootMultiplier_norm_le τ hτm N hN)
  have hdiag (j : Fin 3 → ℤ) :
      (∑' i, γ.n i * ‖inner ℂ (γ.vector i) (B (b j))‖ ^ 2) =
      ∑' i, p.w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2 := by
    rw [← γ.operator_quadratic, he]
    exact sandwichOperator_quadratic p hσ0 hσm hM (B (b j))
  refine ⟨bounded_nuclear_summable γ.n γ.vector γ.occ_nonneg hγs B
    (rootMultiplier_norm_le τ hτm N hN), ?_⟩
  calc
    _ = ∑' i, p.w i * ‖B (v i)‖ ^ 2 :=
      hγ.2.symm.trans ((tsum_congr hdiag).trans hv.2)
    _ = ∑' i, p.w i * (∫ θ, τ θ * σ θ ∂μcell) := by
      apply tsum_congr
      intro i
      congr 1
      rw [rootMultiplier_norm_sq τ hτ0 hτm N hN]
      apply integral_congr_ae
      filter_upwards [(hσ i).coeFn_toLp] with θ hθ
      change τ θ * ‖featureVector σ hσ i θ‖ ^ 2 = τ θ * σ θ
      change τ θ * ‖(hσ i).toLp (densityFeature σ i) θ‖ ^ 2 = _
      rw [hθ, densityFeature_norm_sq hσ0]
    _ = _ := by rw [tsum_mul_right, p.hasSum_one.tsum_eq, one_mul]

/-- Finite extended spectral density gives a genuinely summable real series a.e. -/
theorem density_tsum_ae (γ : DensityMatrix) :
    ∀ᵐ θ ∂μcell, Summable (fun i => γ.n i * ‖γ.φ i θ‖ ^ 2) ∧
      γ.density θ = ∑' i, γ.n i * ‖γ.φ i θ‖ ^ 2 := by
  filter_upwards [γ.densityENN_lt_top_ae] with θ hθ
  let q : ℕ → NNReal := fun i => ⟨γ.n i * ‖γ.φ i θ‖ ^ 2,
    mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)⟩
  have hqfin : (∑' i, (q i : ℝ≥0∞)) ≠ ∞ := by
    have heq : (∑' i, (q i : ℝ≥0∞)) = γ.densityENN θ := by
      apply tsum_congr
      intro i
      rw [ENNReal.coe_nnreal_eq]
      rfl
    rw [heq]
    exact hθ.ne
  have hq : Summable q := ENNReal.tsum_coe_ne_top_iff_summable.mp hqfin
  have hs : Summable (fun i => γ.n i * ‖γ.φ i θ‖ ^ 2) := NNReal.summable_coe.mpr hq
  refine ⟨hs, ?_⟩
  change (∑' i, ENNReal.ofReal (γ.n i * ‖γ.φ i θ‖ ^ 2)).toReal = _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))]

/-- Bounded multiplication tests of the real density equal the spectral weighted
trace. Integrability of the test and summability of the trace are explicit outputs. -/
theorem density_weighted_integral (γ : DensityMatrix) (τ : Cell → ℝ)
    (hτ0 : ∀ θ, 0 ≤ τ θ) (hτm : AEStronglyMeasurable τ μcell)
    (N : ℝ) (hN : ∀ θ, τ θ ≤ N) :
    Integrable (fun θ => τ θ * γ.density θ) μcell ∧
      Summable (fun i => γ.n i * ‖rootMultiplier τ hτm N hN (γ.vector i)‖ ^ 2) ∧
      (∫ θ, τ θ * γ.density θ ∂μcell) =
        ∑' i, γ.n i * ‖rootMultiplier τ hτm N hN (γ.vector i)‖ ^ 2 := by
  have hτb : ∀ᵐ θ ∂μcell, ‖τ θ‖ ≤ N := Eventually.of_forall fun θ => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hτ0 θ)] using hN θ
  have hfi (i : ℕ) : Integrable (fun θ => τ θ * (γ.n i * ‖γ.φ i θ‖ ^ 2)) μcell :=
    ((γ.orbital_integrable_norm_sq i).const_mul (γ.n i)).bdd_mul hτm hτb
  have hnorm (i : ℕ) : (∫ θ, ‖τ θ * (γ.n i * ‖γ.φ i θ‖ ^ 2)‖ ∂μcell) ≤ N * γ.n i := by
    simp only [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hτ0 _) (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)))]
    calc
      _ ≤ ∫ θ, N * (γ.n i * ‖γ.φ i θ‖ ^ 2) ∂μcell :=
        integral_mono (hfi i) (((γ.orbital_integrable_norm_sq i).const_mul _).const_mul _)
          (fun θ => mul_le_mul_of_nonneg_right (hN θ)
            (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)))
      _ = _ := by rw [integral_const_mul, integral_const_mul, γ.orbital_integral_norm_sq, mul_one]
  have hsNorm : Summable (fun i => ∫ θ, ‖τ θ * (γ.n i * ‖γ.φ i θ‖ ^ 2)‖ ∂μcell) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun θ => norm_nonneg _)
      hnorm (γ.trace_summable.mul_left N)
  have hγs : Summable (fun i => γ.n i * ‖γ.vector i‖ ^ 2) := by
    simpa only [γ.vector_norm, one_pow, mul_one] using γ.trace_summable
  refine ⟨γ.density_integrable.bdd_mul hτm hτb,
    bounded_nuclear_summable γ.n γ.vector γ.occ_nonneg hγs
      (rootMultiplier τ hτm N hN) (rootMultiplier_norm_le τ hτm N hN), ?_⟩
  calc
    _ = ∫ θ, ∑' i, τ θ * (γ.n i * ‖γ.φ i θ‖ ^ 2) ∂μcell := by
      apply integral_congr_ae
      filter_upwards [density_tsum_ae γ] with θ hθ
      rw [hθ.2, tsum_mul_left]
    _ = ∑' i, ∫ θ, τ θ * (γ.n i * ‖γ.φ i θ‖ ^ 2) ∂μcell :=
      (integral_tsum_of_summable_integral_norm hfi hsNorm).symm
    _ = _ := by
      apply tsum_congr
      intro i
      rw [rootMultiplier_norm_sq τ hτ0 hτm N hN, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(γ.memL2 i).coeFn_toLp] with θ hθ
      change τ θ * (γ.n i * ‖γ.φ i θ‖ ^ 2) = γ.n i * (τ θ * ‖γ.vector i θ‖ ^ 2)
      change τ θ * (γ.n i * ‖γ.φ i θ‖ ^ 2) =
        γ.n i * (τ θ * ‖(γ.memL2 i).toLp (γ.φ i) θ‖ ^ 2)
      rw [hθ]
      ring

/-- The actual spectral record has exactly the prescribed density a.e., not merely
the correct total trace. -/
theorem sandwich_density_eq (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) (γ : DensityMatrix)
    (he : γ.operator = sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM)) :
    γ.density =ᵐ[μcell] σ := by
  have hσi := profile_integrable hσ0 (densityFeature_memLp hσm hM)
  apply Integrable.ae_eq_of_forall_setIntegral_eq γ.density σ γ.density_integrable hσi
  intro s hs _
  let τ : Cell → ℝ := s.indicator (fun _ => 1)
  have hτ0 (θ : Cell) : 0 ≤ τ θ := by by_cases hθ : θ ∈ s <;> simp [τ, hθ]
  have hτ1 (θ : Cell) : τ θ ≤ 1 := by by_cases hθ : θ ∈ s <;> simp [τ, hθ]
  have hτm : AEStronglyMeasurable τ μcell := aestronglyMeasurable_const.indicator hs
  have htest := (density_weighted_integral γ τ hτ0 hτm 1 hτ1).2.2.trans
    (sandwich_weighted_norm_trace p hσ0 hσm hM γ he τ hτ0 hτm 1 hτ1).2
  have hind (f : Cell → ℝ) : (fun θ => τ θ * f θ) = s.indicator f := by
    funext θ
    by_cases hθ : θ ∈ s <;> simp [τ, hθ]
  rw [hind, hind, integral_indicator hs, integral_indicator hs] at htest
  exact htest

end ThermalCrystals.GridMinimizer
