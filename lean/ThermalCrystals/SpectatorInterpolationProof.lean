import ThermalCrystals.Inputs.SpectatorInterpolation

/-!
# Proof of the whole-space interpolation input (Agmon / Gagliardo–Nirenberg)

`spectatorInterpolation : SpectatorInterpolation` proves the three-dimensional
inequality `‖g‖_∞ ≤ K ‖g‖₂^{1/4} ‖g‖_{H²}^{3/4}` (Nirenberg 1959, the case
`j = 0`, `m = 2`, `p = ∞`, `a = 3/4`; Agmon's inequality) for the shared
`MemH2On`/`h2NormOn` interface. The proof uses Mathlib's L² Fourier transform
(`Lp.fourierTransformₗᵢ`), its agreement with the tempered-distribution Fourier
transform, the Fourier transform of tempered line derivatives, and the density
of compactly supported Schwartz functions. The constant is
`agmonConst = 2 (∫ (1+|x|²)⁻²)^{1/2} + 1`.
-/

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff LineDeriv Real SchwartzMap

noncomputable section
namespace ThermalCrystals
namespace AgmonFourier

local notation "𝐛" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The real and imaginary parts of a smooth compactly supported complex function. -/
theorem weak_complex_test {f D : Phys → ℂ} {i : Fin 3} (h : HasWeakPartialOn f D univ i)
    (u : Phys → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ x, fderiv ℝ u x (𝐛 i) * f x = -∫ x, u x * D x := by
  obtain ⟨hf, hD, weak⟩ := h
  rw [Measure.restrict_univ] at hf hD
  let ur : Phys → ℝ := fun x => (u x).re
  let ui : Phys → ℝ := fun x => (u x).im
  have hur : ContDiff ℝ ∞ ur := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ ∞ ui := Complex.imCLM.contDiff.comp hu
  have hcr : HasCompactSupport ur := hc.comp_left Complex.zero_re
  have hci : HasCompactSupport ui := hc.comp_left Complex.zero_im
  have hd := hu.differentiable (by simp)
  have dr (x : Phys) (v : Phys) : fderiv ℝ ur x v = (fderiv ℝ u x v).re := by
    have := (Complex.reCLM.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.reCLM ∘ u) x v = _
    rw [this]; rfl
  have di (x : Phys) (v : Phys) : fderiv ℝ ui x v = (fderiv ℝ u x v).im := by
    have := (Complex.imCLM.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.imCLM ∘ u) x v = _
    rw [this]; rfl
  have wr := weak ur hur hcr (subset_univ _)
  have wi := weak ui hui hci (subset_univ _)
  -- integrability of the four pairings
  have memC {φ : Phys → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
      MemLp (fun x => (φ x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hφ).memLp_of_hasCompactSupport
      (hφc.comp_left Complex.ofReal_zero)
  have hdr : Continuous fun x => fderiv ℝ ur x (𝐛 i) :=
    (hur.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi : Continuous fun x => fderiv ℝ ui x (𝐛 i) :=
    (hui.continuous_fderiv (by simp)).clm_apply continuous_const
  have I1 : Integrable (fun x => (fderiv ℝ ur x (𝐛 i) : ℂ) * f x) :=
    (memC hdr (hcr.fderiv_apply (𝕜 := ℝ) _)).integrable_mul hf
  have I2 : Integrable (fun x => (fderiv ℝ ui x (𝐛 i) : ℂ) * f x) :=
    (memC hdi (hci.fderiv_apply (𝕜 := ℝ) _)).integrable_mul hf
  have I3 : Integrable (fun x => (ur x : ℂ) * D x) := (memC hur.continuous hcr).integrable_mul hD
  have I4 : Integrable (fun x => (ui x : ℂ) * D x) := (memC hui.continuous hci).integrable_mul hD
  simp only [Complex.real_smul] at wr wi
  have e1 : (fun x => fderiv ℝ u x (𝐛 i) * f x) =
      fun x => (fderiv ℝ ur x (𝐛 i) : ℂ) * f x + Complex.I * ((fderiv ℝ ui x (𝐛 i) : ℂ) * f x) := by
    funext x
    rw [dr, di]
    conv_lhs => rw [← Complex.re_add_im (fderiv ℝ u x (𝐛 i))]
    ring
  have e2 : (fun x => u x * D x) =
      fun x => (ur x : ℂ) * D x + Complex.I * ((ui x : ℂ) * D x) := by
    funext x
    conv_lhs => rw [← Complex.re_add_im (u x)]
    ring
  rw [e1, e2, integral_add I1 (I2.const_mul _), integral_add I3 (I4.const_mul _),
    integral_const_mul, integral_const_mul, wr, wi]
  ring

theorem memLp_univ {f : Phys → ℂ} (h : MemLp f 2 (volume.restrict univ)) : MemLp f 2 volume := by
  rwa [Measure.restrict_univ] at h

/-- A weak partial derivative on the whole space is the tempered derivative of
the L² class. -/
theorem weak_tempered {f D : Phys → ℂ} {i : Fin 3} (h : HasWeakPartialOn f D univ i)
    (hf : MemLp f 2 volume) (hD : MemLp D 2 volume) :
    ∂_{𝐛 i} ((hf.toLp f : Lp ℂ 2 (volume : Measure Phys)) : 𝓢'(Phys, ℂ)) =
      ((hD.toLp D : Lp ℂ 2 (volume : Measure Phys)) : 𝓢'(Phys, ℂ)) := by
  have key : ∀ u ∈ {u : 𝓢(Phys, ℂ) | HasCompactSupport (u : Phys → ℂ)},
      (∂_{𝐛 i} ((hf.toLp f : Lp ℂ 2 (volume : Measure Phys)) : 𝓢'(Phys, ℂ))) u =
        ((hD.toLp D : Lp ℂ 2 (volume : Measure Phys)) : 𝓢'(Phys, ℂ)) u := by
    intro u hu
    rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    have hud : Differentiable ℝ (u : Phys → ℂ) := u.differentiable
    have e1 : ∫ x, (-∂_{𝐛 i} u) x • (hf.toLp f) x = -∫ x, fderiv ℝ u x (𝐛 i) * f x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, neg_apply, SchwartzMap.lineDerivOp_apply,
        (hud x).lineDeriv_eq_fderiv, smul_eq_mul, neg_mul]
    have e2 : ∫ x, u x • (hD.toLp D) x = ∫ x, u x * D x := by
      refine integral_congr_ae ?_
      filter_upwards [hD.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    rw [e1, e2, weak_complex_test h u (u.smooth ⊤) hu, neg_neg]
  exact DFunLike.coe_injective (Continuous.ext_on (SchwartzMap.dense_hasCompactSupport (E := Phys) (F := ℂ))
    (map_continuous _) (map_continuous _) key)

/-- The complex Schwartz function of a real smooth compactly supported test. -/
def realTest {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : 𝓢(Phys, ℂ) :=
  (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)

theorem realTest_apply {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x : Phys) :
    realTest hφ hc x = (φ x : ℂ) := rfl

theorem pairing_realTest (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (F : Lp ℂ 2 (volume : Measure Phys)) :
    ((F : 𝓢'(Phys, ℂ)) (realTest hφ hc)) = ∫ x, φ x • F x := by
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [realTest_apply, Complex.real_smul]

/-- Fourier side of two tempered derivatives in the same direction. -/
theorem fourier_second {G D1 D2 : Lp ℂ 2 (volume : Measure Phys)} (m : Phys)
    (h1 : ∂_{m} (G : 𝓢'(Phys, ℂ)) = (D1 : 𝓢'(Phys, ℂ)))
    (h2 : ∂_{m} (D1 : 𝓢'(Phys, ℂ)) = (D2 : 𝓢'(Phys, ℂ))) :
    (⇑(𝓕 D2 : Lp ℂ 2 (volume : Measure Phys)) : Phys → ℂ) =ᵐ[volume] fun ξ => (-(4 * π^2 * (inner ℝ ξ m)^2) : ℝ) • (𝓕 G : Lp ℂ 2 (volume : Measure Phys)) ξ := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (p := 2) (by norm_num)
  · have hc : Continuous fun ξ : Phys => (-(4 * π^2 * (inner ℝ ξ m)^2) : ℝ) := by fun_prop
    exact ((Lp.memLp (𝓕 G)).locallyIntegrable (p := 2) (by norm_num)).continuous_smul hc
  · intro φ hφ hc
    rw [← pairing_realTest φ hφ hc, ← Lp.fourier_toTemperedDistribution_eq, ← h2, ← h1,
      TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    have hg : (fun x : Phys => ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    simp
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg, realTest_apply, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- An L² function whose L² Fourier transform is integrable is a.e. the inverse
Fourier integral of that transform. -/
theorem ae_eq_fourierInv (G : Lp ℂ 2 (volume : Measure Phys))
    (hH : Integrable (⇑(𝓕 G : Lp ℂ 2 (volume : Measure Phys)))) :
    (G : Phys → ℂ) =ᵐ[volume] 𝓕⁻ (⇑(𝓕 G : Lp ℂ 2 (volume : Measure Phys))) := by
  set H := ⇑(𝓕 G : Lp ℂ 2 (volume : Measure Phys)) with hHdef
  have hcont : Continuous (𝓕⁻ H) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hH)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp G).locallyIntegrable (p := 2) (by norm_num)
  · exact hcont.locallyIntegrable
  · intro φ hφ hc
    rw [← pairing_realTest φ hφ hc]
    conv_lhs => rw [← FourierPair.fourierInv_fourier_eq (F := Lp ℂ 2 (volume : Measure Phys)) G]
    rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply, SchwartzMap.fourierInv_coe]
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ Phys)
      (μ := volume) (ν := volume) Real.continuous_fourierChar
      (by simpa using (continuous_inner (𝕜 := ℝ) (E := Phys)).neg)
      (realTest hφ hc).integrable hH
    have e2 : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (-innerₗ Phys).flip H x = 𝓕⁻ H x := by
      intro x
      rw [Real.fourierInv_eq]
      simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply, LinearMap.neg_apply,
        innerₗ_apply_apply, neg_neg]
      simp_rw [real_inner_comm]
    have e1 : ∀ ξ, 𝓕⁻ (⇑(realTest hφ hc)) ξ =
        VectorFourier.fourierIntegral 𝐞 volume (-innerₗ Phys) (⇑(realTest hφ hc)) ξ := fun ξ => rfl
    simp only [e1, ← hHdef]
    rw [this]
    simp only [e2, realTest_apply, Complex.real_smul, smul_eq_mul]

/-- The sup bound by the L¹ norm of the Fourier transform. -/
theorem eLpNorm_top_le (G : Lp ℂ 2 (volume : Measure Phys))
    (hH : Integrable (⇑(𝓕 G : Lp ℂ 2 (volume : Measure Phys)))) :
    eLpNorm (G : Phys → ℂ) ∞ volume ≤
      ENNReal.ofReal (∫ ξ, ‖(𝓕 G : Lp ℂ 2 (volume : Measure Phys)) ξ‖) := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable G)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_eq_fourierInv G hH] with x hx
  rw [hx, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [Circle.norm_smul]

/-! ## The weight `(R² + |ξ|²)⁻¹` -/

theorem weight_integrable : Integrable (fun x : Phys => ((1 + ‖x‖^2)^2)⁻¹) := by
  have := integrable_rpow_neg_one_add_norm_sq (E := Phys) (μ := volume) (r := 4)
    (by simp [finrank_euclideanSpace]; norm_num)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [show (-4/2 : ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- `∫ (1 + |x|²)⁻²` over three-space. -/
def weightConst : ℝ := ∫ x : Phys, ((1 + ‖x‖^2)^2)⁻¹

theorem weightR_eq {R : ℝ} (hR : 0 < R) (x : Phys) :
    ((R^2 + ‖x‖^2)^2)⁻¹ = (R^4)⁻¹ * ((1 + ‖R⁻¹ • x‖^2)^2)⁻¹ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le]
  field_simp

theorem weightR_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : Phys => ((R^2 + ‖x‖^2)^2)⁻¹) := by
  refine ((weight_integrable.comp_smul (inv_ne_zero hR.ne')).const_mul (R^4)⁻¹).congr
    (Eventually.of_forall fun x => ?_)
  simp only [weightR_eq hR]

theorem weightR_integral {R : ℝ} (hR : 0 < R) :
    ∫ x : Phys, ((R^2 + ‖x‖^2)^2)⁻¹ = weightConst / R := by
  have h := Measure.integral_comp_smul (volume : Measure Phys)
    (fun x : Phys => ((1 + ‖x‖^2)^2)⁻¹) R⁻¹
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
  simp_rw [weightR_eq hR, integral_const_mul, h, weightConst]
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  field_simp

theorem weightR_eLpNorm {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun x : Phys => (R^2 + ‖x‖^2)⁻¹) 2 volume =
      ENNReal.ofReal ((weightConst / R) ^ (1/2 : ℝ)) := by
  have hw : AEStronglyMeasurable (fun x : Phys => (R^2 + ‖x‖^2)⁻¹) volume := by
    have hc : Continuous fun x : Phys => R^2 + ‖x‖^2 := by fun_prop
    exact (hc.inv₀ fun x => (by positivity : (0:ℝ) < R^2 + ‖x‖^2).ne').aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw]
  have e : ∀ x : Phys, ‖(R^2 + ‖x‖^2)⁻¹‖ₑ ^ (2:ℝ≥0∞).toReal =
      ENNReal.ofReal (((R^2 + ‖x‖^2)^2)⁻¹) := by
    intro x
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, inv_pow]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (weightR_integrable hR)
      (Eventually.of_forall fun x => by positivity), weightR_integral hR,
    ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg _ (by norm_num)]
  have : 0 ≤ weightConst := integral_nonneg fun x => by positivity
  positivity

/-- Weighted Cauchy–Schwarz in frequency. -/
theorem l1_bound {H : Phys → ℂ} (hH : AEStronglyMeasurable H volume) {R : ℝ} (hR : 0 < R) :
    eLpNorm H 1 volume ≤ ENNReal.ofReal ((weightConst / R) ^ (1/2 : ℝ)) *
      (ENNReal.ofReal (R^2) * eLpNorm H 2 volume +
        eLpNorm (fun ξ => (‖ξ‖^2 : ℝ) • H ξ) 2 volume) := by
  have hpos : ∀ ξ : Phys, 0 < R^2 + ‖ξ‖^2 := fun ξ => by positivity
  have hcw : Continuous fun ξ : Phys => R^2 + ‖ξ‖^2 := by fun_prop
  have hw : AEStronglyMeasurable (fun ξ : Phys => (R^2 + ‖ξ‖^2)⁻¹) volume :=
    (hcw.inv₀ fun x => (hpos x).ne').aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun ξ => (R^2 + ‖ξ‖^2 : ℝ) • H ξ) volume :=
    hcw.aestronglyMeasurable.smul hH
  have hm1 : AEStronglyMeasurable (fun ξ => (R^2 : ℝ) • H ξ) volume :=
    (continuous_const (y := (R^2 : ℝ))).aestronglyMeasurable.smul hH
  have hm2 : AEStronglyMeasurable (fun ξ => (‖ξ‖^2 : ℝ) • H ξ) volume :=
    (continuous_norm.pow 2).aestronglyMeasurable.smul hH
  have split : H = (fun ξ : Phys => (R^2 + ‖ξ‖^2)⁻¹) • (fun ξ => (R^2 + ‖ξ‖^2 : ℝ) • H ξ) := by
    funext ξ
    change H ξ = (R^2 + ‖ξ‖^2)⁻¹ • ((R^2 + ‖ξ‖^2 : ℝ) • H ξ)
    rw [smul_smul, inv_mul_cancel₀ (hpos ξ).ne', one_smul]
  have sum : (fun ξ => (R^2 + ‖ξ‖^2 : ℝ) • H ξ) =
      (fun ξ => (R^2 : ℝ) • H ξ) + (fun ξ => (‖ξ‖^2 : ℝ) • H ξ) := by
    funext ξ
    change _ = (R^2 : ℝ) • H ξ + (‖ξ‖^2 : ℝ) • H ξ
    rw [add_smul]
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hw hm
  rw [← split, weightR_eLpNorm hR] at h1
  refine h1.trans ?_
  gcongr
  rw [sum]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  rw [show (fun ξ => (R^2 : ℝ) • H ξ) = (R^2 : ℝ) • H from rfl, eLpNorm_const_smul,
    Real.eNorm_of_nonneg (by positivity)]

theorem eLpNorm_lp (F : Lp ℂ 2 (volume : Measure Phys)) :
    eLpNorm (F : Phys → ℂ) 2 volume = ENNReal.ofReal ‖F‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- The rate algebra: at `R = √(B/A)` the two frequency pieces balance. -/
theorem balance {A B c : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hc : 0 ≤ c) :
    (c / Real.sqrt (B / A)) ^ (1/2 : ℝ) * (Real.sqrt (B / A) ^ 2 * A + B) =
      2 * c ^ (1/2 : ℝ) * (A ^ (1/4 : ℝ) * B ^ (3/4 : ℝ)) := by
  have hB : 0 < B := hA.trans_le hAB
  have hBA : 0 < B / A := div_pos hB hA
  rw [Real.sq_sqrt hBA.le, div_mul_cancel₀ _ hA.ne', Real.div_rpow hc (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hBA.le, Real.div_rpow hB.le hA.le]
  have e : B = B ^ (1/4 : ℝ) * B ^ (3/4 : ℝ) := by
    rw [← Real.rpow_add hB]; norm_num
  have h1 : 0 < B ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hB _
  have h2 : 0 < A ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hA _
  norm_num
  rw [show B + B = 2 * (B ^ (1/4 : ℝ) * B ^ (3/4 : ℝ)) by rw [← e]; ring]
  field_simp

/-- The constant of the interpolation inequality. -/
def agmonConst : ℝ := 2 * weightConst ^ (1/2 : ℝ) + 1

theorem weightConst_nonneg : 0 ≤ weightConst := integral_nonneg fun _ => by positivity

theorem agmonConst_pos : 0 < agmonConst := by
  unfold agmonConst
  have := Real.rpow_nonneg weightConst_nonneg (1/2 : ℝ)
  linarith

/-- The L² form of the interpolation inequality. -/
theorem agmon_L2 (G : Lp ℂ 2 (volume : Measure Phys)) {B : ℝ} (hGB : ‖G‖ ≤ B)
    (hQ : eLpNorm (fun ξ => (‖ξ‖^2 : ℝ) • (𝓕 G : Lp ℂ 2 (volume : Measure Phys)) ξ) 2 volume ≤
      ENNReal.ofReal B) :
    eLpNorm (G : Phys → ℂ) ∞ volume ≤
      ENNReal.ofReal (agmonConst * ‖G‖ ^ (1/4 : ℝ) * B ^ (3/4 : ℝ)) := by
  rcases (norm_nonneg G).eq_or_lt with h0 | hA
  · have hG : G = 0 := norm_eq_zero.1 h0.symm
    subst hG
    rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume), eLpNorm_zero]
    exact bot_le
  set A := ‖G‖ with hAdef
  set H := ⇑(𝓕 G : Lp ℂ 2 (volume : Measure Phys)) with hHdef
  have hB : 0 < B := hA.trans_le hGB
  set R := Real.sqrt (B / A) with hRdef
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos hB hA)
  have hHm : AEStronglyMeasurable H volume := Lp.aestronglyMeasurable _
  have hH2 : eLpNorm H 2 volume = ENNReal.ofReal A := by
    rw [hHdef, eLpNorm_lp, Lp.norm_fourier_eq]
  have l1 := l1_bound hHm hR
  rw [hH2] at l1
  have l1' : eLpNorm H 1 volume ≤
      ENNReal.ofReal (2 * weightConst ^ (1/2 : ℝ) * (A ^ (1/4 : ℝ) * B ^ (3/4 : ℝ))) := by
    refine l1.trans ?_
    rw [← balance hA hGB weightConst_nonneg, ← hRdef]
    calc ENNReal.ofReal ((weightConst / R) ^ (1/2 : ℝ)) *
          (ENNReal.ofReal (R^2) * ENNReal.ofReal A +
            eLpNorm (fun ξ => (‖ξ‖^2 : ℝ) • H ξ) 2 volume)
        ≤ ENNReal.ofReal ((weightConst / R) ^ (1/2 : ℝ)) *
          (ENNReal.ofReal (R^2) * ENNReal.ofReal A + ENNReal.ofReal B) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg R),
          ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg R) hA.le) hB.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg weightConst_nonneg hR.le) _)]
  have hint : Integrable H := by
    rw [← memLp_one_iff_integrable]
    exact l1'.trans_lt ENNReal.ofReal_lt_top
  refine (eLpNorm_top_le G hint).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm hint, ← eLpNorm_one_eq_lintegral_eNorm hHm]
  refine l1'.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : 0 ≤ A ^ (1/4 : ℝ) * B ^ (3/4 : ℝ) := by positivity
  rw [mul_assoc agmonConst]
  exact mul_le_mul_of_nonneg_right (by unfold agmonConst; linarith) hp

theorem norm_toLp_univ {f : Phys → ℂ} (h : MemLp f 2 (volume.restrict univ)) :
    ‖(memLp_univ h).toLp f‖ = ‖h.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, Measure.restrict_univ]

theorem inner_sum_sq (ξ : Phys) : ∑ i : Fin 3, (inner ℝ ξ (𝐛 i)) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [EuclideanSpace.inner_basisFun_real]

/-- The frequency-weighted transform is controlled by the diagonal second derivatives
of any H² data. -/
theorem weighted_bound {g : Phys → ℂ} (d : H2Data g univ) :
    eLpNorm (fun ξ => (‖ξ‖^2 : ℝ) •
        (𝓕 ((memLp_univ d.memL2).toLp g) : Lp ℂ 2 (volume : Measure Phys)) ξ) 2 volume ≤
      ENNReal.ofReal (d.norm / (4 * π^2)) := by
  set G := (memLp_univ d.memL2).toLp g
  let D1 (i : Fin 3) := (memLp_univ (d.firstL2 i)).toLp (d.first i)
  let D2 (i : Fin 3) := (memLp_univ (d.secondL2 i i)).toLp (d.second i i)
  have T1 (i : Fin 3) : ∂_{𝐛 i} (G : 𝓢'(Phys, ℂ)) = (D1 i : 𝓢'(Phys, ℂ)) :=
    weak_tempered (d.weak_first i) _ _
  have T2 (i : Fin 3) : ∂_{𝐛 i} (D1 i : 𝓢'(Phys, ℂ)) = (D2 i : 𝓢'(Phys, ℂ)) :=
    weak_tempered (d.weak_second i i) _ _
  have F (i : Fin 3) := fourier_second (𝐛 i) (T1 i) (T2 i)
  have hπ : 0 < 4 * π^2 := by positivity
  have hsum : (fun ξ => (‖ξ‖^2 : ℝ) • (𝓕 G : Lp ℂ 2 (volume : Measure Phys)) ξ) =ᵐ[volume]
      (-(4 * π^2))⁻¹ • ((⇑(𝓕 (D2 0) : Lp ℂ 2 (volume : Measure Phys)) +
        ⇑(𝓕 (D2 1) : Lp ℂ 2 (volume : Measure Phys))) +
          ⇑(𝓕 (D2 2) : Lp ℂ 2 (volume : Measure Phys))) := by
    filter_upwards [F 0, F 1, F 2] with ξ h0 h1 h2
    simp only [Pi.smul_apply, Pi.add_apply, h0, h1, h2]
    rw [← add_smul, ← add_smul, smul_smul, ← inner_sum_sq ξ, Fin.sum_univ_three]
    congr 1
    field_simp
    ring
  rw [eLpNorm_congr_ae hsum, eLpNorm_const_smul]
  have n (i : Fin 3) : eLpNorm (⇑(𝓕 (D2 i) : Lp ℂ 2 (volume : Measure Phys))) 2 volume =
      ENNReal.ofReal ‖(d.secondL2 i i).toLp (d.second i i)‖ := by
    rw [eLpNorm_lp, Lp.norm_fourier_eq, norm_toLp_univ]
  have tri := (eLpNorm_add_le (μ := volume) (p := 2)
      (f := ⇑(𝓕 (D2 0) : Lp ℂ 2 (volume : Measure Phys)) +
        ⇑(𝓕 (D2 1) : Lp ℂ 2 (volume : Measure Phys)))
      (g := ⇑(𝓕 (D2 2) : Lp ℂ 2 (volume : Measure Phys))) (by norm_num)).trans
    (add_le_add_left (eLpNorm_add_le (by norm_num)) _)
  rw [n, n, n] at tri
  have diag : ‖(d.secondL2 0 0).toLp (d.second 0 0)‖ + ‖(d.secondL2 1 1).toLp (d.second 1 1)‖ +
      ‖(d.secondL2 2 2).toLp (d.second 2 2)‖ ≤ d.norm := by
    have hd : ∑ i : Fin 3, ‖(d.secondL2 i i).toLp (d.second i i)‖ ≤
        ∑ i, ∑ j, ‖(d.secondL2 i j).toLp (d.second i j)‖ :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => ‖(d.secondL2 i j).toLp (d.second i j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    rw [Fin.sum_univ_three] at hd
    have h1 : 0 ≤ ∑ i, ‖(d.firstL2 i).toLp (d.first i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    unfold H2Data.norm
    linarith [norm_nonneg (d.memL2.toLp g)]
  calc ‖(-(4 * π^2))⁻¹‖ₑ * eLpNorm (⇑(𝓕 (D2 0) : Lp ℂ 2 (volume : Measure Phys)) +
        ⇑(𝓕 (D2 1) : Lp ℂ 2 (volume : Measure Phys)) +
          ⇑(𝓕 (D2 2) : Lp ℂ 2 (volume : Measure Phys))) 2 volume
      ≤ ENNReal.ofReal (4 * π^2)⁻¹ * (ENNReal.ofReal ‖(d.secondL2 0 0).toLp (d.second 0 0)‖ +
          ENNReal.ofReal ‖(d.secondL2 1 1).toLp (d.second 1 1)‖ +
          ENNReal.ofReal ‖(d.secondL2 2 2).toLp (d.second 2 2)‖) := by
        gcongr
        · rw [← ofReal_norm, norm_inv, norm_neg, Real.norm_of_nonneg hπ.le]
    _ ≤ ENNReal.ofReal (d.norm / (4 * π^2)) := by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
          ← ENNReal.ofReal_mul (inv_nonneg.2 hπ.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left diag (inv_nonneg.2 hπ.le)

end AgmonFourier

open AgmonFourier in
/-- **The whole-space interpolation input is a theorem.** For every `g ∈ H²(ℝ³)`
(the shared `MemH2On` interface on `univ`),
`‖g‖_∞ ≤ K ‖g‖₂^{1/4} ‖g‖_{H²}^{3/4}`. Proof by the Fourier route: the weak
derivatives are tempered derivatives, so the diagonal second derivatives have
Fourier transforms `−4π² ξᵢ² ĝ`; Cauchy–Schwarz against the weight
`(R² + |ξ|²)⁻¹`, whose square integrates to `C/R`, bounds `‖ĝ‖₁` by
`C R^{−1/2} (R² ‖g‖₂ + ‖|ξ|² ĝ‖₂)`; `R = (‖g‖_{H²}/‖g‖₂)^{1/2}` balances the
two terms; and `‖g‖_∞ ≤ ‖ĝ‖₁` by Fourier inversion. -/
theorem spectatorInterpolation : SpectatorInterpolation := by
  refine ⟨⟨agmonConst, agmonConst_pos, ?_⟩⟩
  intro g hg
  set G := (memLp_univ hg.memLp).toLp g with hGdef
  have hnorm : ‖hg.memLp.toLp g‖ = ‖G‖ := (norm_toLp_univ hg.memLp).symm
  set Q := eLpNorm (fun ξ => (‖ξ‖^2 : ℝ) • (𝓕 G : Lp ℂ 2 (volume : Measure Phys)) ξ) 2 volume
  have hQd (d : H2Data g univ) : Q ≤ ENNReal.ofReal d.norm := by
    refine (weighted_bound d).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : 1 ≤ 4 * π^2 := by nlinarith [Real.pi_gt_three]
    exact div_le_self d.norm_nonneg h4
  obtain ⟨d0⟩ := hg
  have hQfin : Q ≠ (⊤ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQd d0)
  have hQ : Q ≤ ENNReal.ofReal (h2NormOn g univ) := by
    rw [← ENNReal.ofReal_toReal hQfin]
    refine ENNReal.ofReal_le_ofReal (le_csInf (Set.range_nonempty_iff_nonempty.2 ⟨d0⟩) ?_)
    rintro t ⟨d, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal d.norm_nonneg (hQd d)
  have hGB : ‖G‖ ≤ h2NormOn g univ := hnorm ▸ l2Norm_le_h2NormOn ⟨d0⟩
  have main := agmon_L2 G hGB hQ
  rw [eLpNorm_congr_ae (memLp_univ (MemH2On.memLp ⟨d0⟩)).coeFn_toLp.symm, hnorm]
  exact main

end ThermalCrystals
