module

public import ThermalCrystals.Ground.EvenFourierRepresentative
public import ThermalCrystals.Ground.EvenFourierUniform

/-!
# Even functions with `(n+1)/2 + 3/2` derivatives in `L²(ℝ^(n+1))`

A tempered distribution in the Sobolev space of order `s = (n+1)/2 + 3/2` is a bounded continuous
function `u`. If `u` is even, then `‖u X - u 0‖ ≤ C ‖u‖_{H^s} ‖X‖^(3/2)` with one constant for all
dimensions, and `u X - u 0 = o(‖X‖^(3/2))`.
-/

@[expose] public noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped ContDiff Topology FourierTransform SchwartzMap BoundedContinuousFunction
namespace ThermalCrystals.Ground.EvenFourier

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The function `g ∈ L²` is the Fourier transform of `f` times `(1 + ‖ξ‖²)^(s/2)`, so that `‖g‖₂`
is the norm of `f` in the Sobolev space of order `s`. -/
def IsWeightedRow (f : 𝓢'(Space n,H)) (g : Lp H 2 (volume : Measure (Space n))) : Prop :=
  smulLeftCLM H (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (order n / 2) : ℝ)) (𝓕 f) = g

/-- The distribution `f` is the function `u`. -/
def Represents (f : 𝓢'(Space n,H)) (u : Space n → H) : Prop :=
  ∀ φ : 𝓢(Space n,ℂ), f φ = ∫ x, φ x • u x

omit [CompleteSpace H] in
private theorem l2Size_eq_norm (g : Lp H 2 (volume : Measure (Space n))) : l2Size g = ‖g‖ := by
  have eq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [MeasureTheory.L2.inner_def] at eq
  simp only [inner_self_eq_norm_sq_to_K] at eq
  change (∫ x, (↑‖g x‖ : ℂ)^2) = (↑‖g‖ : ℂ)^2 at eq
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at eq
  exact (congrArg Real.sqrt (Complex.ofReal_injective eq)).trans (Real.sqrt_sq (norm_nonneg _))

private theorem inverse_pairing (φ : 𝓢(Space n,ℂ)) {h : Space n → H} (hh : Integrable h) :
    (∫ ξ, (𝓕⁻ φ) ξ • h ξ) = ∫ x, φ x • (𝓕⁻ h) x := by
  have hc : Continuous (fun p : Space n × Space n => (-innerₗ (Space n)) p.1 p.2) := continuous_inner.neg
  simpa [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, VectorFourier.fourierIntegral,
    real_inner_comm] using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ (Space n))) Real.continuous_fourierChar hc φ.integrable hh

/-- The Fourier transform `weight · g` as an element of `L¹`. -/
private def spectrumL1 (g : Lp H 2 (volume : Measure (Space n))) : Lp H 1 (volume : Measure (Space n)) :=
  (weight_memLp n).ofReal.toLp (fun ξ : Space n => (weight n ξ : ℂ)) • g

omit [CompleteSpace H] in
private theorem spectrumL1_ae (g : Lp H 2 (volume : Measure (Space n))) :
    ⇑(spectrumL1 g) =ᵐ[volume] spectrum g := by
  have hw : MemLp (fun ξ : Space n => (weight n ξ : ℂ)) 2 volume := (weight_memLp n).ofReal
  filter_upwards [Lp.coeFn_lpSMul (r := 1) (hw.toLp _) g, hw.coeFn_toLp] with ξ hξ hwξ
  change (hw.toLp _ • g : Lp H 1 volume) ξ = _
  rw [hξ]
  change (hw.toLp _ ξ) • g ξ = _
  rw [hwξ]
  exact Complex.coe_smul _ _

private theorem fourier_eq_spectrumL1 {f : 𝓢'(Space n,H)} {g : Lp H 2 (volume : Measure (Space n))}
    (hg : IsWeightedRow f g) : 𝓕 f = (spectrumL1 g : 𝓢'(Space n,H)) := by
  unfold spectrumL1
  have ht : (fun ξ : Space n => (weight n ξ : ℂ)).HasTemperateGrowth := by unfold weight; fun_prop
  rw [Lp.toTemperedDistribution_smul_eq ht, ← hg, smulLeftCLM_smulLeftCLM_apply (by fun_prop) ht]
  convert (smulLeftCLM_const 1 (𝓕 f)).symm using 1
  · simp
  · congr
    ext ξ
    rw [Pi.mul_apply]
    unfold weight
    norm_cast
    rw [← Real.rpow_add (by positivity)]
    ring_nf
    simp

private theorem spectrum_pairing (φ : 𝓢(Space n,ℂ)) (g : Lp H 2 (volume : Measure (Space n))) :
    (∫ ξ, (𝓕⁻ φ) ξ • spectrum g ξ) = ∫ x, φ x • (𝓕⁻ (spectrum g)) x :=
  inverse_pairing (n := n) (H := H) (h := spectrum (g : Space n → H)) φ
    (integrable_spectrum (g := (g : Space n → H)) (Lp.memLp g))

private theorem test_frequency {f : 𝓢'(Space n,H)} {g : Lp H 2 (volume : Measure (Space n))}
    (hg : IsWeightedRow f g) (φ : 𝓢(Space n,ℂ)) :
    f φ = ∫ ξ, (𝓕⁻ φ) ξ • spectrum g ξ := by
  calc f φ = (𝓕⁻ (𝓕 f)) φ := by rw [fourierInv_fourier_eq]
       _ = ∫ ξ, (𝓕⁻ φ) ξ • spectrumL1 g ξ := by
         rw [TemperedDistribution.fourierInv_apply, fourier_eq_spectrumL1 hg, Lp.toTemperedDistribution_apply]
       _ = _ := by
         apply integral_congr_ae
         filter_upwards [spectrumL1_ae g] with ξ he
         rw [he]

private theorem inverse_represents {f : 𝓢'(Space n,H)} {g : Lp H 2 (volume : Measure (Space n))}
    (hg : IsWeightedRow f g) : Represents f (𝓕⁻ (spectrum g)) :=
  fun φ => (test_frequency hg φ).trans (spectrum_pairing φ g)

/-- Two continuous functions that represent the same distribution are equal. -/
theorem Represents.unique {f : 𝓢'(Space n,H)} {u v : Space n → H}
    (hu : Represents f u) (hv : Represents f v) (huc : Continuous u) (hvc : Continuous v) : u = v := by
  apply Measure.eq_of_ae_eq (μ := volume) _ huc hvc
  apply ae_eq_of_integral_contDiff_smul_eq huc.locallyIntegrable hvc.locallyIntegrable
  intro φ hφ hcs
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hcs.comp_left rfl
  have hc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  simpa [Complex.coe_smul] using (hu (hcomp.toSchwartzMap hc)).symm.trans (hv (hcomp.toSchwartzMap hc))

/-- A distribution in the Sobolev space of order `s` is the inverse Fourier transform of an
integrable function, and so a bounded continuous function. -/
theorem exists_continuous_representative {f : 𝓢'(Space n,H)} (hf : MemSobolev (order n) 2 f) :
    ∃ (g : Lp H 2 (volume : Measure (Space n))) (u : Space n →ᵇ H), IsWeightedRow f g ∧
      (u : Space n → H) = 𝓕⁻ (spectrum g) ∧ Represents f u := by
  obtain ⟨g,hg⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp hf
  have h1 := memLp_one_iff_integrable.mpr (integrable_spectrum (Lp.memLp g))
  have heq := Real.Lp.fourierTransformInv_toLp h1
  exact ⟨g,_,hg,heq,heq ▸ inverse_represents hg⟩

/-- **Even functions in the Sobolev space of order `(n+1)/2 + 3/2`**, with the norm of the
weighted Fourier transform. The constant is the same in every dimension. -/
theorem even_remainder_of_row {f : 𝓢'(Space n,H)} {g : Lp H 2 (volume : Measure (Space n))}
    (hg : IsWeightedRow f g) {u : Space n → H} (huc : Continuous u)
    (hu : Represents f u) (he : Function.Even u) :
    (∀ X, ‖u X - u 0‖ ≤ absoluteConstant * ‖g‖ * ‖X‖ ^ (3/2 : ℝ)) ∧
      (fun X => u X-u 0) =o[𝓝 0] (fun X => ‖X‖ ^ (3/2 : ℝ)) := by
  have h1 := memLp_one_iff_integrable.mpr (integrable_spectrum (Lp.memLp g))
  have cont : Continuous (𝓕⁻ (spectrum (g : Space n → H))) :=
    Real.Lp.fourierTransformInv_toLp h1 ▸ (Real.Lp.fourierTransformInv (h1.toLp _)).continuous
  have eq := hu.unique (inverse_represents hg) huc cont
  rw [eq] at he ⊢
  obtain ⟨big,small⟩ := even_inverse_remainder g (Lp.memLp g) he
  rw [l2Size_eq_norm] at big
  refine ⟨fun X => (big X).trans ?_,small⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (constant_le_absolute n) (norm_nonneg _))
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Even functions in the Sobolev space of order `(n+1)/2 + 3/2`**, with the norm of the Bessel
potential of `f`, which by Plancherel's theorem is the norm of the weighted Fourier transform. -/
theorem even_remainder_of_bessel {f : 𝓢'(Space n,H)} {b : Lp H 2 (volume : Measure (Space n))}
    (hb : besselPotential (Space n) H (order n) f = b)
    {u : Space n → H} (huc : Continuous u) (hu : Represents f u) (he : Function.Even u) :
    (∀ X, ‖u X - u 0‖ ≤ absoluteConstant * ‖b‖ * ‖X‖ ^ (3/2 : ℝ)) ∧
      (fun X => u X-u 0) =o[𝓝 0] (fun X => ‖X‖ ^ (3/2 : ℝ)) := by
  have hrow : IsWeightedRow f (𝓕 b) := by
    unfold IsWeightedRow
    rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply,hb,Lp.fourier_toTemperedDistribution_eq]
  simpa only [Lp.norm_fourier_eq] using even_remainder_of_row hrow huc hu he

end ThermalCrystals.Ground.EvenFourier
