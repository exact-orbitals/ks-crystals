import ThermalCrystals.Ground.SobolevTraceBase

/-!
# The Fourier side of Hilbert-valued Sobolev jets

For a complex Hilbert space `H` whose real structure is the restriction of the complex one
(`[InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H]`), this file connects the
weak-derivative jets of `IsHilbertSobolevJet` with Mathlib's tempered distributions, the unitary
`L²` Fourier transform and the Bessel potential spaces.

* `l2Class f` is the `L²` class of `f` (zero when `f` is not square integrable),
  `l2Distribution f` its tempered distribution and `l2Fourier f` its `L²` Fourier transform.
* `normedSpace_eq_complexToReal`: under the scalar tower the real normed structure is
  `NormedSpace.complexToReal`, so the Bochner integrals of the jet predicate are Mathlib's.
* F1 `weakGradient_lineDerivOp`: a weak gradient of square integrable functions, tested against
  real smooth compactly supported functions, is the distributional gradient (by density of
  compactly supported Schwartz functions).
* F2 `jet_fourier_word`: `l2Fourier (J w) = (∏ᵢ 2πi ξ_{wᵢ}) • l2Fourier (J [])` almost everywhere.
* F3 `jet_fourier_energy`: `(2π)^{2k} ∫ ‖ξ‖^{2k} ‖l2Fourier (J []) ξ‖² = hardyJetIntegral J k []`.
* F4 `jet_memSobolev`: the Bessel potential of order `p` of `l2Distribution (J [])` is an `L²`
  class `b` with `‖b‖² = ∑_{k ≤ p} (p choose k) hardyJetIntegral J k [] / (2π)^{2k}`.

The Mathlib modules `Mathlib.Analysis.Distribution.Sobolev` and `Mathlib.Analysis.Fourier.LpSpace`
reach this file through `SobolevTraceBase` (the project's `Defs` imports all of Mathlib).
-/

noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open scoped ContDiff FourierTransform SchwartzMap LineDeriv ENNReal

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-! ## Definitions -/

section Defs

variable {n : ℕ}

section L2
variable {H : Type*} [NormedAddCommGroup H]

open Classical in
/-- The `L²` class of a function on `ℝⁿ`, and `0` when the function is not square integrable. -/
def l2Class (f : Euc n → H) : Lp H 2 (volume : Measure (Euc n)) :=
  if h : MemLp f 2 (volume : Measure (Euc n)) then h.toLp f else 0

end L2

section Distribution
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The tempered distribution of a function on `ℝⁿ` through its `L²` class. -/
def l2Distribution (f : Euc n → H) : 𝓢'(Euc n, H) :=
  Lp.toTemperedDistribution (l2Class f)

end Distribution

section Fourier
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `L²` Fourier transform (Mathlib's unitary `Lp` transform) of the `L²` class. -/
def l2Fourier (f : Euc n → H) : Lp H 2 (volume : Measure (Euc n)) :=
  𝓕 (l2Class f)

end Fourier

end Defs

/-! ## The real structure of a complex Hilbert space -/

/-- The real structure of a compatible pair is the restriction of the complex one, so the
Bochner integrals of the jet predicate and of Mathlib's Fourier analysis agree. -/
theorem normedSpace_eq_complexToReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] :
    (InnerProductSpace.toNormedSpace : NormedSpace ℝ H) = NormedSpace.complexToReal := by
  have hsmul : ∀ (r : ℝ) (x : H), r • x = (r : ℂ) • x := fun r x => by
    rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]
  have key : ∀ A B : NormedSpace ℝ H, A.toModule = B.toModule → A = B := by
    intro A B h
    cases A
    cases B
    cases h
    rfl
  exact key _ _ (Module.ext' _ _ hsmul)

/-! ## `L²` classes as tempered distributions (complex structure only) -/

section Complex

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

/-- The `L²` class of a square integrable function. -/
theorem l2Class_of_memLp {f : Euc n → H} (hf : MemLp f 2 (volume : Measure (Euc n))) :
    l2Class f = hf.toLp f := by
  simp [l2Class, hf]

/-- The `L²` class of a square integrable function is a version of it. -/
theorem l2Class_ae_eq {f : Euc n → H} (hf : MemLp f 2 (volume : Measure (Euc n))) :
    ⇑(l2Class f) =ᵐ[(volume : Measure (Euc n))] f := by
  rw [l2Class_of_memLp hf]
  exact hf.coeFn_toLp

/-- The `L²` class of (a version of) an `L²` class is that class. -/
theorem l2Class_coeFn (F : Lp H 2 (volume : Measure (Euc n))) : l2Class ⇑F = F := by
  rw [l2Class_of_memLp (Lp.memLp F), Lp.toLp_coeFn]

/-- The squared norm of an `L²` class is the integral of the squared pointwise norm. -/
theorem sobolevTrace_norm_sq_eq_integral (F : Lp H 2 (volume : Measure (Euc n))) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂(volume : Measure (Euc n)) := by
  rw [Lp.norm_def, (Lp.memLp F).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => by positivity)]
  norm_num

variable [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The distribution of a square integrable function, on a Schwartz test. -/
theorem l2Distribution_apply {f : Euc n → H} (hf : MemLp f 2 (volume : Measure (Euc n)))
    (φ : 𝓢(Euc n, ℂ)) :
    l2Distribution f φ = ∫ x, φ x • f x ∂(volume : Measure (Euc n)) := by
  rw [l2Distribution, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [l2Class_ae_eq hf] with x hx
  rw [hx]

omit [CompleteSpace H] in
/-- A complex multiple splits into the real multiples by the real and imaginary parts. -/
private theorem complex_smul_eq_re_add_im (z : ℂ) (y : H) :
    z • y = z.re • y + Complex.I • (z.im • y) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]

omit [CompleteSpace H] in
/-- The weak gradient identity extends from real to complex compactly supported Schwartz
tests. -/
private theorem weak_complex_schwartz_test {f : Euc n → H} {g : Fin n → Euc n → H}
    (hf : LocallyIntegrable f (volume : Measure (Euc n)))
    (hg : ∀ j, LocallyIntegrable (g j) (volume : Measure (Euc n)))
    (hw : HasHilbertWeakGradientN f g) (φ : 𝓢(Euc n, ℂ)) (hφ : HasCompactSupport (φ : Euc n → ℂ))
    (j : Fin n) :
    ∫ x, (-∂_{EuclideanSpace.single j (1 : ℝ)} φ) x • f x ∂(volume : Measure (Euc n)) =
      ∫ x, φ x • g j x ∂(volume : Measure (Euc n)) := by
  set e : Euc n := EuclideanSpace.single j (1 : ℝ)
  have hs : ContDiff ℝ ∞ (φ : Euc n → ℂ) := φ.smooth ⊤
  set φ₁ : Euc n → ℝ := fun x => (φ x).re with hφ₁
  set φ₂ : Euc n → ℝ := fun x => (φ x).im with hφ₂
  have h₁ : ContDiff ℝ ∞ φ₁ := Complex.reCLM.contDiff.comp hs
  have h₂ : ContDiff ℝ ∞ φ₂ := Complex.imCLM.contDiff.comp hs
  have c₁ : HasCompactSupport φ₁ := hφ.comp_left Complex.zero_re
  have c₂ : HasCompactSupport φ₂ := hφ.comp_left Complex.zero_im
  have hd : ∀ x, DifferentiableAt ℝ (φ : Euc n → ℂ) x := fun x =>
    (hs.differentiable (by simp)) x
  have d₁ : ∀ x, fderiv ℝ φ₁ x e = (fderiv ℝ (φ : Euc n → ℂ) x e).re := fun x => by
    show fderiv ℝ (Complex.reCLM ∘ (φ : Euc n → ℂ)) x e = _
    rw [Complex.reCLM.fderiv_comp_left (hd x)]
    rfl
  have d₂ : ∀ x, fderiv ℝ φ₂ x e = (fderiv ℝ (φ : Euc n → ℂ) x e).im := fun x => by
    show fderiv ℝ (Complex.imCLM ∘ (φ : Euc n → ℂ)) x e = _
    rw [Complex.imCLM.fderiv_comp_left (hd x)]
    rfl
  have hsum : ∀ x, ∑ i, e i • g i x = g j x := fun x => by
    simp [e, PiLp.single_apply]
  have w₁ := hw φ₁ h₁ c₁ e
  have w₂ := hw φ₂ h₂ c₂ e
  simp only [hsum] at w₁ w₂
  have iA : ∀ ψ : Euc n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => fderiv ℝ ψ x e • f x) (volume : Measure (Euc n)) := fun ψ hψ hc =>
    hf.integrable_smul_left_of_hasCompactSupport
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ e)
  have iB : ∀ ψ : Euc n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => ψ x • g j x) (volume : Measure (Euc n)) := fun ψ hψ hc =>
    (hg j).integrable_smul_left_of_hasCompactSupport hψ.continuous hc
  have p1 : ∀ x, (-∂_{e} φ) x • f x =
      -(fderiv ℝ φ₁ x e • f x + Complex.I • (fderiv ℝ φ₂ x e • f x)) := fun x => by
    rw [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, neg_smul, d₁, d₂,
      complex_smul_eq_re_add_im]
  have p2 : ∀ x, φ x • g j x = φ₁ x • g j x + Complex.I • (φ₂ x • g j x) := fun x =>
    complex_smul_eq_re_add_im _ _
  have iA' : Integrable (fun x => Complex.I • (fderiv ℝ φ₂ x e • f x))
      (volume : Measure (Euc n)) := (iA φ₂ h₂ c₂).smul Complex.I
  have iB' : Integrable (fun x => Complex.I • (φ₂ x • g j x)) (volume : Measure (Euc n)) :=
    (iB φ₂ h₂ c₂).smul Complex.I
  simp_rw [p1, p2]
  rw [integral_neg, integral_add (iA φ₁ h₁ c₁) iA', integral_add (iB φ₁ h₁ c₁) iB', integral_smul,
    integral_smul, w₁, w₂, smul_neg, neg_add, neg_neg, neg_neg]

/-- F1, complex form: a weak gradient of square integrable functions, tested against real smooth
compactly supported functions, is the distributional gradient. -/
theorem sobolevTrace_lineDerivOp_of_weak {f : Euc n → H} {g : Fin n → Euc n → H}
    (hf : MemLp f 2 (volume : Measure (Euc n))) (hg : ∀ j, MemLp (g j) 2 (volume : Measure (Euc n)))
    (hw : HasHilbertWeakGradientN f g) (j : Fin n) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} (l2Distribution f) = l2Distribution (g j) := by
  have key : Set.EqOn
      (⇑(∂_{EuclideanSpace.single j (1 : ℝ)} (l2Distribution f) : 𝓢'(Euc n, H)))
      ⇑(l2Distribution (g j)) {φ : 𝓢(Euc n, ℂ) | HasCompactSupport (φ : Euc n → ℂ)} := by
    intro φ hφ
    rw [lineDerivOp_apply_apply, l2Distribution_apply hf, l2Distribution_apply (hg j)]
    exact weak_complex_schwartz_test (hf.locallyIntegrable (by norm_num))
      (fun i => (hg i).locallyIntegrable (by norm_num)) hw φ hφ j
  ext φ
  exact congrFun (Continuous.ext_on SchwartzMap.dense_hasCompactSupport (map_continuous _)
    (map_continuous _) key) φ

/-- The distributional Fourier transform of `l2Distribution f` is the distribution of the `L²`
Fourier transform. -/
theorem fourier_l2Distribution (f : Euc n → H) :
    𝓕 (l2Distribution f) = (l2Fourier f : 𝓢'(Euc n, H)) :=
  Lp.fourier_toTemperedDistribution_eq (l2Class f)

/-- Plancherel for `l2Fourier`. -/
theorem integral_norm_sq_l2Fourier {f : Euc n → H} (hf : MemLp f 2 (volume : Measure (Euc n))) :
    ∫ ξ, ‖l2Fourier f ξ‖ ^ 2 ∂(volume : Measure (Euc n)) =
      ∫ x, ‖f x‖ ^ 2 ∂(volume : Measure (Euc n)) := by
  rw [← sobolevTrace_norm_sq_eq_integral, l2Fourier, Lp.norm_fourier_eq,
    sobolevTrace_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [l2Class_ae_eq hf] with x hx
  rw [hx]

/-- The inverse `L²` Fourier transform is an isometry. -/
theorem sobolevTrace_norm_fourierInv (F : Lp H 2 (volume : Measure (Euc n))) : ‖𝓕⁻ F‖ = ‖F‖ :=
  (Lp.fourierTransformₗᵢ (Euc n) H).symm.norm_map F

/-- Multiplying the distribution of an `L²` class by a function of temperate growth gives the
distribution of the pointwise product, when the product is square integrable. -/
theorem sobolevTrace_smulLeftCLM_toTemperedDistribution {m : Euc n → ℂ}
    (hm : m.HasTemperateGrowth) (F : Lp H 2 (volume : Measure (Euc n)))
    (hG : MemLp (fun ξ => m ξ • F ξ) 2 (volume : Measure (Euc n))) :
    smulLeftCLM H m (F : 𝓢'(Euc n, H)) = (hG.toLp _ : 𝓢'(Euc n, H)) := by
  ext u
  rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, mul_comm, ← smul_smul]

/-- If the product of the distribution of an `L²` class `F` with a function `m` of temperate
growth is the distribution of an `L²` class `G`, then `G = m • F` almost everywhere. -/
theorem sobolevTrace_ae_eq_smul_of_smulLeftCLM {m : Euc n → ℂ} (hm : m.HasTemperateGrowth)
    {F G : Lp H 2 (volume : Measure (Euc n))}
    (h : smulLeftCLM H m (F : 𝓢'(Euc n, H)) = (G : 𝓢'(Euc n, H))) :
    ⇑G =ᵐ[(volume : Measure (Euc n))] fun ξ => m ξ • F ξ := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp G).locallyIntegrable (by norm_num))
    (((Lp.memLp F).locallyIntegrable (by norm_num)).continuous_smul hm.1.continuous) ?_
  intro φ hφ hc
  have hu₁ : HasCompactSupport (fun x => (φ x : ℂ)) := hc.comp_left Complex.ofReal_zero
  have hu₂ : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hu : ∀ x, hu₁.toSchwartzMap hu₂ x = (φ x : ℂ) := fun _ => rfl
  have e1 := congrArg (fun T : 𝓢'(Euc n, H) => T (hu₁.toSchwartzMap hu₂)) h
  simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply hm, hu] at e1
  simp only [← Complex.coe_smul]
  rw [← e1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm, ← smul_smul]

/-- One Fourier step: if `∂ⱼ f = g` as distributions, then the `L²` Fourier transform of `g` is
`2πi ξⱼ` times that of `f`. -/
theorem l2Fourier_ae_eq_of_lineDerivOp {f g : Euc n → H} (j : Fin n)
    (h : ∂_{EuclideanSpace.single j (1 : ℝ)} (l2Distribution f) = l2Distribution g) :
    ⇑(l2Fourier g) =ᵐ[(volume : Measure (Euc n))] fun ξ =>
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) • l2Fourier f ξ := by
  set ι : Euc n → ℂ := fun ξ => ((inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) with hιd
  have hι : ι.HasTemperateGrowth := by fun_prop
  have hm : ((2 * Real.pi * Complex.I : ℂ) • ι).HasTemperateGrowth := by
    rw [hιd]
    fun_prop
  have key : smulLeftCLM H ((2 * Real.pi * Complex.I : ℂ) • ι) (l2Fourier f : 𝓢'(Euc n, H)) =
      (l2Fourier g : 𝓢'(Euc n, H)) := by
    rw [← fourier_l2Distribution, ← fourier_l2Distribution, ← h, fourier_lineDerivOp_eq,
      smulLeftCLM_smul hι]
    rfl
  filter_upwards [sobolevTrace_ae_eq_smul_of_smulLeftCLM hm key] with ξ hξ
  rw [hξ]
  simp [ι, EuclideanSpace.inner_single_right]

/-- The Bessel potential of order `s` of `l2Distribution f`, when the weighted Fourier transform
is square integrable: it is the inverse transform of the weighted transform. -/
theorem besselPotential_l2Distribution (f : Euc n → H) (s : ℝ)
    (hG : MemLp (fun ξ : Euc n => (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • l2Fourier f ξ) 2
      (volume : Measure (Euc n))) :
    besselPotential (Euc n) H s (l2Distribution f) =
      ((𝓕⁻ (hG.toLp _) : Lp H 2 (volume : Measure (Euc n))) : 𝓢'(Euc n, H)) := by
  rw [besselPotential, fourierMultiplierCLM_apply, fourier_l2Distribution,
    sobolevTrace_smulLeftCLM_toTemperedDistribution (by fun_prop) _ hG,
    Lp.fourierInv_toTemperedDistribution_eq]

end Complex

/-! ## F1–F5 for compatible real and complex structures -/

section Jet

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

/-- F1. The bridge from real test functions to Schwartz tests: a weak gradient of square
integrable functions is the distributional gradient. -/
theorem weakGradient_lineDerivOp (f : Euc n → H) (g : Fin n → Euc n → H)
    (hf : MemLp f 2 (volume : Measure (Euc n))) (hg : ∀ j, MemLp (g j) 2 (volume : Measure (Euc n)))
    (hw : HasHilbertWeakGradientN f g) :
    ∀ j, ∂_{EuclideanSpace.single j (1 : ℝ)} (l2Distribution f) = l2Distribution (g j) := by
  rw [normedSpace_eq_complexToReal] at hw
  exact sobolevTrace_lineDerivOp_of_weak hf hg hw

/-- One level of a jet: the Fourier transform of `J (j :: w)` is `2πi ξⱼ` times that of `J w`. -/
theorem jet_fourier_cons {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J)
    (j : Fin n) {w : List (Fin n)} (hw : w.length < p) :
    ⇑(l2Fourier (J (j :: w))) =ᵐ[(volume : Measure (Euc n))] fun ξ =>
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) • l2Fourier (J w) ξ :=
  l2Fourier_ae_eq_of_lineDerivOp j (weakGradient_lineDerivOp (J w) (fun i => J (i :: w))
    (hJ.memLp w hw.le) (fun i => hJ.memLp (i :: w) (by simpa using hw)) (hJ.weak w hw) j)

/-- F2. Every level of a jet has the Fourier transform of the base multiplied by the word
symbol `∏ 2πi ξ_{wᵢ}`. -/
theorem jet_fourier_word (J : List (Fin n) → Euc n → H) (hJ : IsHilbertSobolevJet p J) :
    ∀ w : List (Fin n), w.length ≤ p →
      ⇑(l2Fourier (J w)) =ᵐ[(volume : Measure (Euc n))] fun ξ =>
        (w.map fun i => (2 * Real.pi * Complex.I * (ξ i : ℂ))).prod • l2Fourier (J []) ξ
  | [], _ => ae_of_all _ fun ξ => by simp
  | j :: w, hw => by
    have hw' : w.length < p := by simpa using hw
    filter_upwards [jet_fourier_cons hJ j hw', jet_fourier_word J hJ w hw'.le] with ξ h1 h2
    rw [h1, h2, List.map_cons, List.prod_cons, smul_smul]

/-- The weighted Fourier integrals of the levels of a jet: integrability and Plancherel on each
order, at every level `w` with `k + |w| ≤ p`. -/
theorem jet_fourier_energy_level {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J) :
    ∀ (k : ℕ) (w : List (Fin n)), k + w.length ≤ p →
      Integrable (fun ξ => ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J w) ξ‖ ^ 2) (volume : Measure (Euc n)) ∧
      (2 * Real.pi) ^ (2 * k) *
          ∫ ξ, ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J w) ξ‖ ^ 2 ∂(volume : Measure (Euc n)) =
        hardyJetIntegral J k w
  | 0, w, hw => by
    simp only [mul_zero, pow_zero, one_mul, hardyJetIntegral]
    exact ⟨(Lp.memLp _).integrable_norm_pow two_ne_zero,
      integral_norm_sq_l2Fourier (hJ.memLp w (by omega))⟩
  | k + 1, w, hw => by
    have IH := fun j : Fin n =>
      jet_fourier_energy_level hJ k (j :: w) (by simp only [List.length_cons]; omega)
    have hc := fun j : Fin n => jet_fourier_cons hJ j (w := w) (by omega)
    have hae : (fun ξ => ∑ j, ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J (j :: w)) ξ‖ ^ 2)
        =ᵐ[(volume : Measure (Euc n))]
        fun ξ => (2 * Real.pi) ^ 2 * (‖ξ‖ ^ (2 * (k + 1)) * ‖l2Fourier (J w) ξ‖ ^ 2) := by
      filter_upwards [ae_all_iff.2 hc] with ξ hξ
      have hn : ‖ξ‖ ^ 2 = ∑ j, (ξ j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have ht : ∀ j, ‖l2Fourier (J (j :: w)) ξ‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ j) ^ 2 * ‖l2Fourier (J w) ξ‖ ^ 2 := by
        intro j
        rw [hξ j, norm_smul]
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, sq_abs]
      calc ∑ j, ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J (j :: w)) ξ‖ ^ 2
          = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J w) ξ‖ ^ 2 * ∑ j, (ξ j) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [ht j]; ring
        _ = _ := by rw [← hn]; ring
    have hint : Integrable (fun ξ => ∑ j, ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J (j :: w)) ξ‖ ^ 2)
        (volume : Measure (Euc n)) :=
      integrable_finsetSum _ fun j _ => (IH j).1
    have hpi : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · refine ((hint.congr hae).const_mul ((2 * Real.pi) ^ 2)⁻¹).congr (ae_of_all _ fun ξ => ?_)
      field_simp
    · rw [hardyJetIntegral]
      calc (2 * Real.pi) ^ (2 * (k + 1)) *
            ∫ ξ, ‖ξ‖ ^ (2 * (k + 1)) * ‖l2Fourier (J w) ξ‖ ^ 2 ∂(volume : Measure (Euc n))
          = (2 * Real.pi) ^ (2 * k) * ∫ ξ, (2 * Real.pi) ^ 2 *
              (‖ξ‖ ^ (2 * (k + 1)) * ‖l2Fourier (J w) ξ‖ ^ 2) ∂(volume : Measure (Euc n)) := by
            rw [integral_const_mul]
            ring
        _ = (2 * Real.pi) ^ (2 * k) * ∫ ξ, ∑ j, ‖ξ‖ ^ (2 * k) *
              ‖l2Fourier (J (j :: w)) ξ‖ ^ 2 ∂(volume : Measure (Euc n)) := by
            rw [integral_congr_ae hae]
        _ = ∑ j, hardyJetIntegral J k (j :: w) := by
            rw [integral_finsetSum _ fun j _ => (IH j).1, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => (IH j).2

/-- The weighted Fourier integrals of a jet through its order are finite. -/
theorem jet_fourier_integrable (J : List (Fin n) → Euc n → H) (hJ : IsHilbertSobolevJet p J)
    {k : ℕ} (hk : k ≤ p) :
    Integrable (fun ξ => ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J []) ξ‖ ^ 2) (volume : Measure (Euc n)) :=
  (jet_fourier_energy_level hJ k [] (by simpa using hk)).1

/-- F3. Plancherel on each order: the weighted Fourier integral is the ordered seminorm. -/
theorem jet_fourier_energy (J : List (Fin n) → Euc n → H) (hJ : IsHilbertSobolevJet p J) :
    ∀ k ≤ p,
      (2 * Real.pi) ^ (2 * k) *
          ∫ ξ, ‖ξ‖ ^ (2 * k) * ‖l2Fourier (J []) ξ‖ ^ 2
            ∂(volume : Measure (Euc n)) =
        hardyJetIntegral J k [] :=
  fun k hk => (jet_fourier_energy_level hJ k [] (by simpa using hk)).2

/-- F4. A jet of order `p` is a native Sobolev distribution of order `p`, with the exact Bessel
norm. In particular `MemSobolev (p : ℝ) 2 (l2Distribution (J []))`. -/
theorem jet_memSobolev (J : List (Fin n) → Euc n → H) (hJ : IsHilbertSobolevJet p J) :
    ∃ b : Lp H 2 (volume : Measure (Euc n)),
      besselPotential (Euc n) H (p : ℝ) (l2Distribution (J [])) = b ∧
      ‖b‖ ^ 2 = ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * hardyJetIntegral J k [] / (2 * Real.pi) ^ (2 * k) := by
  have hsq : ∀ ξ : Euc n, ((1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ p := fun ξ => by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) p]
    congr 1
    push_cast
    ring
  have hpt : ∀ ξ : Euc n,
      ‖(((1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2) : ℝ) : ℂ) • l2Fourier (J []) ξ‖ ^ 2 =
        ∑ k ∈ Finset.range (p + 1),
          (p.choose k : ℝ) * (‖ξ‖ ^ (2 * k) * ‖l2Fourier (J []) ξ‖ ^ 2) := fun ξ => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      hsq, add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, pow_mul]
    ring
  have hint : ∀ k ∈ Finset.range (p + 1), Integrable
      (fun ξ => (p.choose k : ℝ) * (‖ξ‖ ^ (2 * k) * ‖l2Fourier (J []) ξ‖ ^ 2))
      (volume : Measure (Euc n)) :=
    fun k hk => (jet_fourier_integrable J hJ
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).const_mul _
  have hG : MemLp
      (fun ξ : Euc n => (((1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2) : ℝ) : ℂ) • l2Fourier (J []) ξ) 2
      (volume : Measure (Euc n)) := by
    refine (memLp_two_iff_integrable_sq_norm ?_).2
      ((integrable_finsetSum _ hint).congr (ae_of_all _ fun ξ => (hpt ξ).symm))
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul (Lp.aestronglyMeasurable _)
  refine ⟨𝓕⁻ (hG.toLp _), besselPotential_l2Distribution (J []) (p : ℝ) hG, ?_⟩
  rw [sobolevTrace_norm_fourierInv, sobolevTrace_norm_sq_eq_integral]
  calc ∫ ξ, ‖hG.toLp _ ξ‖ ^ 2 ∂(volume : Measure (Euc n))
      = ∫ ξ, ∑ k ∈ Finset.range (p + 1),
          (p.choose k : ℝ) * (‖ξ‖ ^ (2 * k) * ‖l2Fourier (J []) ξ‖ ^ 2)
            ∂(volume : Measure (Euc n)) := by
        refine integral_congr_ae ?_
        filter_upwards [hG.coeFn_toLp] with ξ hξ
        rw [hξ, hpt]
    _ = ∑ k ∈ Finset.range (p + 1), ∫ ξ,
          (p.choose k : ℝ) * (‖ξ‖ ^ (2 * k) * ‖l2Fourier (J []) ξ‖ ^ 2)
            ∂(volume : Measure (Euc n)) := integral_finsetSum _ hint
    _ = _ := Finset.sum_congr rfl fun k hk => by
        rw [integral_const_mul,
          ← jet_fourier_energy J hJ k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
        field_simp

end Jet

end ThermalCrystals.Ground
