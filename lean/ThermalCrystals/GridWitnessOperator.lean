import ThermalCrystals.GridWitness
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The bounded compact operator of the Fourier feasibility sandwich

The nuclear rank-one series is constructed from the
actual multiplied Fourier modes. No spectral-representation or feasibility conclusion
is assumed. The subsequent conversion to `DensityMatrix` remains a separate proof.
-/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ThermalCrystals.GridMinimizer

abbrev CellHilbert := Lp ℂ 2 μcell

/-- The actual L² vector of a multiplied Fourier mode. -/
def featureVector (σ : Cell → ℝ) (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell)
    (i : ℕ) : CellHilbert := (hσ i).toLp (densityFeature σ i)

/-- Local integrability is explicit here and follows from any one feature being in L². -/
theorem profile_integrable {σ : Cell → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell) : Integrable σ μcell := by
  simpa only [densityFeature_norm_sq hσ0] using (hσ 0).norm.integrable_sq

private theorem norm_toLp_sq {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    ‖hf.toLp f‖ ^ 2 = ∫ θ, ‖f θ‖ ^ 2 ∂μcell := by
  have hi : Integrable (fun θ => inner ℂ ((hf.toLp f : Cell → ℂ) θ)
      ((hf.toLp f : Cell → ℂ) θ)) μcell :=
    L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f)
  calc
    _ = (inner ℂ (hf.toLp f) (hf.toLp f)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = ∫ θ, (inner ℂ ((hf.toLp f : Cell → ℂ) θ) ((hf.toLp f : Cell → ℂ) θ)).re ∂μcell := by
      rw [L2.inner_def]
      exact (integral_re hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with θ hθ
      rw [hθ]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f θ)).symm

theorem featureVector_norm_sq {σ : Cell → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell) (i : ℕ) :
    ‖featureVector σ hσ i‖ ^ 2 = ∫ θ, σ θ ∂μcell := by
  rw [featureVector, norm_toLp_sq]
  simp only [densityFeature_norm_sq hσ0]

/-- Absolute operator-norm convergence of the nuclear sandwich. Its trace bound is the
finite integral of σ; the weight sequence has mass one. -/
theorem sandwich_summable (p : FourierWeights) {σ : Cell → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell) :
    Summable (fun i => (p.w i : ℂ) •
      (rankOne ℂ (featureVector σ hσ i) (featureVector σ hσ i) : CellHilbert →L[ℂ] CellHilbert)) := by
  apply Summable.of_norm
  convert p.hasSum_one.summable.mul_right (∫ θ, σ θ ∂μcell) using 1
  funext i
  rw [norm_smul, norm_rankOne, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (p.nonneg i), ← pow_two, featureVector_norm_sq hσ0 hσ i]

/-- The Fourier projection/heat multiplication sandwich as an actual bounded operator.
The preceding theorem proves absolute convergence of this series. -/
def sandwichOperator (p : FourierWeights) (σ : Cell → ℝ) (_hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell) : CellHilbert →L[ℂ] CellHilbert :=
  ∑' i, (p.w i : ℂ) • rankOne ℂ (featureVector σ hσ i) (featureVector σ hσ i)

private theorem positive_tsum {A : ℕ → CellHilbert →L[ℂ] CellHilbert}
    (hs : Summable A) (hA : ∀ i, (A i).IsPositive) : (∑' i, A i).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  have hc : IsClosed {z : ℂ | (z.re : ℂ) = z ∧ 0 ≤ z.re} :=
    (isClosed_eq (Complex.continuous_ofReal.comp Complex.continuous_re) continuous_id).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hl : Tendsto (fun s : Finset ℕ => inner ℂ ((∑ i ∈ s, A i) x) x) atTop
      (𝓝 (inner ℂ ((∑' i, A i) x) x)) := by
    have hcont : Continuous (fun T : CellHilbert →L[ℂ] CellHilbert => inner ℂ (T x) x) := by fun_prop
    exact hcont.continuousAt.tendsto.comp hs.hasSum
  apply hc.mem_of_tendsto hl
  exact Eventually.of_forall fun s =>
    (ContinuousLinearMap.isPositive_iff_complex _).mp
      (ContinuousLinearMap.isPositive_sum s (fun i _ => hA i)) x

theorem sandwichOperator_isPositive (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell) :
    (sandwichOperator p σ hσ0 hσ).IsPositive := by
  apply positive_tsum (sandwich_summable p hσ0 hσ)
  intro i
  exact (isPositive_rankOne_self (featureVector σ hσ i)).smul_of_nonneg
    (by exact_mod_cast p.nonneg i)

private theorem compact_rankOne (v : CellHilbert) :
    IsCompactOperator (rankOne ℂ v v : CellHilbert →L[ℂ] CellHilbert) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℂ v)).comp_clm (innerSL ℂ v)

/-- The sandwich is compact, as the norm limit of finite-rank partial sums. -/
theorem sandwichOperator_isCompact (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell) :
    IsCompactOperator (sandwichOperator p σ hσ0 hσ) := by
  apply isCompactOperator_of_tendsto (sandwich_summable p hσ0 hσ).hasSum
  apply Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : CellHilbert → CellHilbert))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((compact_rankOne (featureVector σ hσ i)).smul (p.w i : ℂ)).add ih

/-- Bounded measurable density profiles multiply arbitrary L² functions by √σ. -/
theorem root_mul_memLp {σ : Cell → ℝ} (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    MemLp (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) 2 μcell := by
  have hm : AEStronglyMeasurable (fun θ => (Real.sqrt (σ θ) : ℂ)) μcell :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable hσm
  have hb : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ)) ∞ μcell :=
    MemLp.of_bound hm (Real.sqrt M) (Eventually.of_forall fun θ => by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
        Real.sqrt_le_sqrt (hM θ))
  let : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  have he : ((fun θ => (Real.sqrt (σ θ) : ℂ)) • f) =ᵐ[μcell]
      (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) := Eventually.of_forall fun _ => rfl
  exact (memLp_congr_ae he).mp (hb.smul hf)

theorem densityFeature_memLp {σ : Cell → ℝ} (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) (i : ℕ) : MemLp (densityFeature σ i) 2 μcell :=
  root_mul_memLp hσm hM (memH1_mFourier (freeEnum i)).1

private theorem memLp_coe (f : CellHilbert) : MemLp (f : Cell → ℂ) 2 μcell :=
  Lp.memLp f

/-- Moving the real multiplier through the L² inner product gives the Fourier coefficient
of √σ f. Both underlying coefficient integrals have their L² hypotheses. -/
theorem inner_featureVector {σ : Cell → ℝ}
    (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell) (f : CellHilbert)
    (_hroot : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) 2 μcell) (i : ℕ) :
    inner ℂ (featureVector σ hσ i) f =
      coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) (freeEnum i) := by
  rw [L2.inner_def, coeff]
  apply integral_congr_ae
  filter_upwards [(hσ i).coeFn_toLp] with θ hθ
  change inner ℂ ((hσ i).toLp (densityFeature σ i) θ) (f θ) = _
  rw [hθ, UnitAddTorus.mFourier_neg]
  simp only [densityFeature, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

/-- The bounded-operator quadratic form is the previously constructed Fourier sandwich
form. This identifies the actual operator, not just a candidate density formula. -/
theorem sandwichOperator_inner (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell)
    (f : CellHilbert) (hroot : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) 2 μcell) :
    inner ℂ f (sandwichOperator p σ hσ0 hσ f) = (witnessQuadratic p σ (f : Cell → ℂ) hroot : ℂ) := by
  have he := ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ CellHilbert f)).map_tsum
    (sandwich_summable p hσ0 hσ)
  change inner ℂ f (sandwichOperator p σ hσ0 hσ f) =
    ∑' i, inner ℂ f ((p.w i : ℂ) • (inner ℂ (featureVector σ hσ i) f • featureVector σ hσ i)) at he
  rw [he]
  calc
    _ = ∑' i, ((p.w i * ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) (freeEnum i)‖ ^ 2 : ℝ) : ℂ) := by
      apply tsum_congr
      intro i
      rw [inner_smul_right, inner_smul_right,
        ← inner_conj_symm f (featureVector σ hσ i), inner_featureVector hσ f hroot i]
      rw [Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    _ = _ := by
      change (∑' i, ((p.w i * ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ)
        (freeEnum i)‖ ^ 2 : ℝ) : ℂ)) =
          ((∑' i, p.w i * ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ)
            (freeEnum i)‖ ^ 2 : ℝ) : ℂ)
      exact (Complex.ofRealCLM.map_tsum
        (witnessQuadratic_summable (σ := σ) (f := (f : Cell → ℂ)) p hroot)).symm

/-- The faithful heat mixture has zero kernel as an operator on L². -/
theorem sandwichOperator_injective (p : FourierWeights) (hp : ∀ i, 0 < p.w i)
    {σ : Cell → ℝ} (hσpos : ∀ θ, 0 < σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) :
    Function.Injective (sandwichOperator p σ (fun θ => (hσpos θ).le) (densityFeature_memLp hσm hM)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hroot := root_mul_memLp hσm hM (memLp_coe f)
  have he := sandwichOperator_inner p (fun θ => (hσpos θ).le)
    (densityFeature_memLp hσm hM) f hroot
  rw [hf, inner_zero_right] at he
  have hq : witnessQuadratic p σ (f : Cell → ℂ) hroot = 0 := by exact_mod_cast he.symm
  have hzero := (witnessQuadratic_eq_zero_iff p hp hσpos hroot).mp hq
  apply Lp.ext
  exact hzero.trans (Lp.coeFn_zero ℂ 2 μcell).symm

/-- Uniform cap of the actual bounded operator in quadratic-form language. -/
theorem sandwichOperator_bound (p : FourierWeights) {a M : ℝ} (ha : 0 ≤ a)
    (hcap : ∀ i, p.w i ≤ a) {σ : Cell → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσm : AEStronglyMeasurable σ μcell) (hM : ∀ θ, σ θ ≤ M) (f : CellHilbert) :
    (inner ℂ f (sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM) f)).re ≤
      a * M * ‖f‖ ^ 2 := by
  have hf := memLp_coe f
  have hroot := root_mul_memLp hσm hM hf
  rw [sandwichOperator_inner p hσ0 (densityFeature_memLp hσm hM) f hroot, Complex.ofReal_re]
  have hv : hf.toLp (f : Cell → ℂ) = f := by
    apply Lp.ext
    exact hf.coeFn_toLp
  have hn : ‖f‖ ^ 2 = ∫ θ, ‖f θ‖ ^ 2 ∂μcell := by
    calc
      ‖f‖ ^ 2 = ‖hf.toLp (f : Cell → ℂ)‖ ^ 2 := by rw [hv]
      _ = _ := norm_toLp_sq hf
  rw [hn]
  exact witnessQuadratic_le p ha hcap hσ0 hM hf hroot

end ThermalCrystals.GridMinimizer
