module

public import ThermalCrystals.Ground.SobolevTraceEmbedding

/-!
# First-order Taylor expansion of Hilbert-valued jets at the critical order

For a complex Hilbert space `H` whose real structure is the restriction of the complex one, and
a jet `J` of order `p` on `ℝⁿ` with `2p = n + 3` (`IsHilbertSobolevJet p J`), let
`E_p = hardyJetIntegral J p []` and `rep = hilbertRep (J [])`.

* `jet_grad_holder`: `Σⱼ ‖hilbertRep (J [j]) x - hilbertRep (J [j]) y‖² ≤ C ‖x - y‖ E_p`.
* `jet_taylor_littleO_at`: the remainder of the first-order Taylor expansion of `rep` at a point
  is `o(‖h‖^{3/2})`.

The first levels are inverse Fourier transforms (`sobolevTaylor_hilbertRep_level_eq`):
`hilbertRep (J [j]) = 𝓕⁻ (ξ ↦ 2πi ξⱼ • l2Fourier (J []) ξ)`. So the remainder at base point `x`
and increment `h = y - x` is the inverse transform of
`e^{2πi⟨ξ,x⟩} (e^{2πi⟨ξ,h⟩} - 1 - 2πi⟨ξ,h⟩) 𝓕f(ξ)`. With `‖e^{iθ} - 1 - iθ‖ ≤ 2|θ| min |θ| 1`
it is bounded by `∫ min 2 (2π‖h‖‖ξ‖) · 4π‖h‖‖ξ‖ ‖𝓕f ξ‖`. Cauchy–Schwarz with the weight
`‖ξ‖^{2p}` against the Hölder kernel of `SobolevTraceEmbedding` gives the factor `‖h‖³`.
For the little-o the integral is split at `‖ξ‖ = ‖h‖^{-1/4}`: the low part is at most
`8π² ‖h‖^{7/4} ∫ ‖ξ‖ ‖𝓕f ξ‖`, and the high part is at most `‖h‖^{3/2}` times the square root of a
multiple of the tail `∫_{‖ξ‖ > ‖h‖^{-1/4}} ‖ξ‖^{2p} ‖𝓕f ξ‖²`, which tends to `0` by dominated
convergence. The gradient bound is `jet_holder` for the jets `fun w => J (w ++ [j])`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution Set
open scoped FourierTransform

universe u

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)


/-! ## The Taylor kernel bound -/

section Kernel

/-- The Taylor integrand `min 2 (2πh‖ξ‖) · 4πh‖ξ‖ ‖g ξ‖` is integrable when `‖ξ‖ ‖g ξ‖` is. -/
private theorem taylor_integrand_integrable {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {g : Euc n → E} (hg : AEStronglyMeasurable g (volume : Measure (Euc n)))
    (hg1 : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) (volume : Measure (Euc n))) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (fun ξ => min 2 (2 * Real.pi * h * ‖ξ‖) * (4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖))
      (volume : Measure (Euc n)) := by
  refine (hg1.const_mul (8 * Real.pi * h)).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · have hc : Continuous fun ξ : Euc n => min 2 (2 * Real.pi * h * ‖ξ‖) := by fun_prop
    have hc' : Continuous fun ξ : Euc n => 4 * Real.pi * h * ‖ξ‖ := by fun_prop
    exact hc.aestronglyMeasurable.mul (hc'.aestronglyMeasurable.mul hg.norm)
  · have hm : 0 ≤ min 2 (2 * Real.pi * h * ‖ξ‖) := le_min zero_le_two (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm (by positivity))]
    calc min 2 (2 * Real.pi * h * ‖ξ‖) * (4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖)
        ≤ 2 * (4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = 8 * Real.pi * h * (‖ξ‖ * ‖g ξ‖) := by ring

/-- For `2p = N + 4` (dimension `N + 1`) and `h > 0`:
`(∫ min 2 (2πh‖ξ‖) · 4πh‖ξ‖ ‖g ξ‖)² ≤ 64π⁴ κ h³ ∫ ‖ξ‖^{2p} ‖g ξ‖²`, with `κ` the unit Hölder kernel
integral. This is the Hölder kernel bound for `ξ ↦ 4πh‖ξ‖ ‖g ξ‖` at order `p - 1`. -/
private theorem taylor_integral_sq_le {E : Type*} [NormedAddCommGroup E] {N p : ℕ}
    (hpN : 2 * p = N + 4) {g : Euc (N + 1) → E}
    (hg : AEStronglyMeasurable g (volume : Measure (Euc (N + 1))))
    (hp : Integrable (fun ξ => ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2) (volume : Measure (Euc (N + 1))))
    {h : ℝ} (hh : 0 < h) :
    (∫ ξ, min 2 (2 * Real.pi * h * ‖ξ‖) * (4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖)
        ∂(volume : Measure (Euc (N + 1)))) ^ 2 ≤
      64 * Real.pi ^ 4 * (∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1)))) * h ^ 3 *
        ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc (N + 1))) := by
  have hpN' : 2 * (p - 1) = N + 2 := by omega
  have hG0 : ∀ ξ : Euc (N + 1),
      ‖4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖‖ = 4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖ := fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ∀ ξ : Euc (N + 1), ‖ξ‖ ^ (2 * (p - 1)) * ‖4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖‖ ^ 2 =
      16 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2) := fun ξ => by
    rw [hG0, show 2 * p = 2 * (p - 1) + 2 by omega, pow_add]
    ring
  have hGm : AEStronglyMeasurable (fun ξ : Euc (N + 1) => 4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖)
      (volume : Measure (Euc (N + 1))) :=
    (show Continuous fun ξ : Euc (N + 1) => 4 * Real.pi * h * ‖ξ‖ by
      fun_prop).aestronglyMeasurable.mul hg.norm
  have hGp : Integrable (fun ξ : Euc (N + 1) =>
      ‖ξ‖ ^ (2 * (p - 1)) * ‖4 * Real.pi * h * ‖ξ‖ * ‖g ξ‖‖ ^ 2)
      (volume : Measure (Euc (N + 1))) := by
    simp_rw [hpow]
    exact hp.const_mul _
  have hb := sq_integral_phase_le hpN' hGm hGp hh
  simp_rw [hpow] at hb
  simp_rw [hG0] at hb
  rw [integral_const_mul] at hb
  refine hb.trans_eq ?_
  ring

end Kernel

/-! ## The Taylor remainder of an inverse Fourier transform (complex structure only) -/

section Complex

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `‖e^{iθ} - 1 - iθ‖ ≤ 2 |θ| min |θ| 1`. -/
private theorem norm_exp_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp (↑θ * Complex.I) - 1 - ↑θ * Complex.I‖ ≤ 2 * |θ| * min |θ| 1 := by
  have hn : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp
  rcases le_total |θ| 1 with h | h
  · rw [min_eq_left h]
    have := Complex.norm_exp_sub_one_sub_id_le (x := θ * Complex.I) (by rw [hn]; exact h)
    rw [hn] at this
    nlinarith [abs_mul_abs_self θ, sq_abs θ]
  · rw [min_eq_right h, mul_one]
    calc ‖Complex.exp (↑θ * Complex.I) - 1 - ↑θ * Complex.I‖
        ≤ ‖Complex.exp (↑θ * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ |θ| + |θ| := by
          rw [hn, mul_comm]
          refine add_le_add ?_ le_rfl
          simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      _ = 2 * |θ| := by ring

/-- The first-order Taylor remainder of an inverse Fourier transform. If `g` and `‖ξ‖ ‖g ξ‖` are
integrable, then for `h = ‖y - x‖`:
`‖𝓕⁻ g y - 𝓕⁻ g x - Σⱼ (y - x)ⱼ 𝓕⁻ (2πi ξⱼ g) x‖ ≤ ∫ min 2 (2πh‖ξ‖) · 4πh‖ξ‖ ‖g ξ‖`. -/
theorem sobolevTaylor_norm_fourierInv_remainder_le {g : Euc n → H}
    (hg : Integrable g (volume : Measure (Euc n)))
    (hg1 : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) (volume : Measure (Euc n))) (x y : Euc n) :
    ‖𝓕⁻ g y - 𝓕⁻ g x - ∑ j, ((y - x) j : ℂ) •
        𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) • g ξ) x‖ ≤
      ∫ ξ, min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) * (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖g ξ‖)
        ∂(volume : Measure (Euc n)) := by
  set e : Euc n → Euc n → ℂ := fun z ξ =>
    Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) with he
  have hF : ∀ (f : Euc n → H) (z : Euc n), 𝓕⁻ f z = ∫ ξ, e z ξ • f ξ ∂(volume : Measure (Euc n)) :=
    fun f z => Real.fourierInv_eq' f z
  have hen : ∀ z ξ, ‖e z ξ‖ = 1 := fun z ξ => by
    simp only [he]
    exact Complex.norm_exp_ofReal_mul_I _
  have hem : ∀ z, Measurable (e z) := fun z => by
    simp only [he]
    fun_prop
  have hcoord : ∀ (ξ : Euc n) (j : Fin n), |ξ j| ≤ ‖ξ‖ := fun ξ j => by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  have ie : ∀ z, Integrable (fun ξ => e z ξ • g ξ) (volume : Measure (Euc n)) := fun z => by
    refine hg.norm.mono' ((hem z).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, hen, one_mul]
  have iej : ∀ j : Fin n, Integrable (fun ξ => ((y - x) j : ℂ) •
      (e x ξ • ((2 * Real.pi * Complex.I * (ξ j : ℂ)) • g ξ))) (volume : Measure (Euc n)) :=
    fun j => by
    refine Integrable.smul _ ((hg1.const_mul (2 * Real.pi)).mono' ?_ (ae_of_all _ fun ξ => ?_))
    · exact (hem x).aestronglyMeasurable.smul
        ((by fun_prop : Continuous fun ξ : Euc n =>
          (2 * Real.pi * Complex.I * (ξ j : ℂ))).aestronglyMeasurable.smul hg.aestronglyMeasurable)
    · rw [norm_smul, hen, one_mul, norm_smul]
      have hc : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ)‖ = 2 * Real.pi * |ξ j| := by
        simp [abs_of_pos Real.pi_pos]
      rw [hc]
      calc 2 * Real.pi * |ξ j| * ‖g ξ‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖g ξ‖ := by
            gcongr
            exact hcoord ξ j
        _ = 2 * Real.pi * (‖ξ‖ * ‖g ξ‖) := by ring
  have hrem : 𝓕⁻ g y - 𝓕⁻ g x - ∑ j, ((y - x) j : ℂ) •
        𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) • g ξ) x =
      ∫ ξ, (e y ξ - e x ξ - ∑ j, ((y - x) j : ℂ) *
        (e x ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)))) • g ξ ∂(volume : Measure (Euc n)) := by
    have iyx : Integrable (fun ξ => e y ξ • g ξ - e x ξ • g ξ) (volume : Measure (Euc n)) :=
      (ie y).sub (ie x)
    simp only [hF]
    simp_rw [← integral_smul]
    rw [← integral_finsetSum _ (fun j _ => iej j), ← integral_sub (ie y) (ie x),
      ← integral_sub iyx (integrable_finsetSum _ fun j _ => iej j)]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [sub_smul, Finset.sum_smul, smul_smul]
  rw [hrem]
  refine norm_integral_le_of_norm_le
    (taylor_integrand_integrable hg.aestronglyMeasurable hg1 (norm_nonneg (y - x)))
    (ae_of_all _ fun ξ => ?_)
  rw [norm_smul]
  set θ : ℝ := 2 * Real.pi * inner ℝ ξ (y - x) with hθ
  set t : ℝ := 2 * Real.pi * ‖y - x‖ * ‖ξ‖ with ht
  have h1 : e y ξ = e x ξ * Complex.exp (↑θ * Complex.I) := by
    simp only [he, hθ]
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_right]
    push_cast
    ring
  have h2 : ∑ j, ((y - x) j : ℂ) * (e x ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ))) =
      e x ξ * (↑θ * Complex.I) := by
    have hin : inner ℝ ξ (y - x) = ∑ j, ξ j * (y - x) j := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hθ, hin]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hθle : |θ| ≤ t := by
    rw [hθ, ht, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := abs_real_inner_le_norm ξ (y - x)
    calc 2 * Real.pi * |inner ℝ ξ (y - x)| ≤ 2 * Real.pi * (‖ξ‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * Real.pi * ‖y - x‖ * ‖ξ‖ := by ring
  have ht0 : 0 ≤ t := by positivity
  have hD : ‖e y ξ - e x ξ - ∑ j, ((y - x) j : ℂ) *
      (e x ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)))‖ ≤ min 2 t * (2 * t) := by
    rw [h1, h2, show e x ξ * Complex.exp (↑θ * Complex.I) - e x ξ - e x ξ * (↑θ * Complex.I) =
      e x ξ * (Complex.exp (↑θ * Complex.I) - 1 - ↑θ * Complex.I) by ring, norm_mul, hen, one_mul]
    calc ‖Complex.exp (↑θ * Complex.I) - 1 - ↑θ * Complex.I‖ ≤ 2 * |θ| * min |θ| 1 :=
          norm_exp_sub_one_sub_le θ
      _ ≤ 2 * t * min t 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθle zero_le_two) (min_le_min_right _ hθle)
            (le_min (abs_nonneg _) zero_le_one) (by positivity)
      _ = min t 1 * (2 * t) := by ring
      _ ≤ min 2 t * (2 * t) :=
          mul_le_mul_of_nonneg_right
            (le_min ((min_le_right _ _).trans one_le_two) (min_le_left _ _)) (by positivity)
  calc _ ≤ min 2 t * (2 * t) * ‖g ξ‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ = _ := by rw [ht]; ring

end Complex

/-! ## The first levels and the remainder of a jet -/

section Jet

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

/-- For `n + 2 < 2p`, the representative of the first level `J [j]` of a jet is the inverse
Fourier transform of `2πi ξⱼ` times the `L²` Fourier transform of the base. -/
theorem sobolevTaylor_hilbertRep_level_eq {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hnp : n + 2 < 2 * p) (j : Fin n) :
    hilbertRep (J [j]) =
      𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) • l2Fourier (J []) ξ) := by
  have hJj : IsHilbertSobolevJet (p - 1) (fun z => J (z ++ [j])) :=
    hJ.from_component [j] (by simp only [List.length_singleton]; omega)
  have h1 := sobolevEmbed_hilbertRep_eq_fourierInv hJj (by omega)
  simp only [List.nil_append] at h1
  rw [h1]
  have h2 := jet_fourier_cons hJ j (w := []) (by simp only [List.length_nil]; omega)
  funext x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae h2 _

/-- For `n + 2 < 2p`, `‖ξ‖ ‖l2Fourier (J []) ξ‖` is integrable. -/
private theorem jet_integrable_norm_mul {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hnp : n + 2 < 2 * p) :
    Integrable (fun ξ => ‖ξ‖ * ‖l2Fourier (J []) ξ‖) (volume : Measure (Euc n)) := by
  have hj : ∀ j : Fin n, Integrable (fun ξ : Euc n => |ξ j| * ‖l2Fourier (J []) ξ‖)
      (volume : Measure (Euc n)) := fun j => by
    have hJj : IsHilbertSobolevJet (p - 1) (fun z => J (z ++ [j])) :=
      hJ.from_component [j] (by simp only [List.length_singleton]; omega)
    have hi := sobolevEmbed_l2Fourier_integrable hJj (by omega)
    simp only [List.nil_append] at hi
    have h2 := jet_fourier_cons hJ j (w := []) (by simp only [List.length_nil]; omega)
    refine (hi.norm.const_mul (2 * Real.pi)⁻¹).congr (h2.mono fun ξ hξ => ?_)
    simp only
    rw [hξ, norm_smul]
    have hc : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ)‖ = 2 * Real.pi * |ξ j| := by
      simp [abs_of_pos Real.pi_pos]
    rw [hc]
    field_simp
  have hsum := integrable_finsetSum Finset.univ fun j _ => hj j
  refine hsum.mono' ((continuous_norm.aestronglyMeasurable).mul
    (Lp.aestronglyMeasurable _).norm) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h2 := EuclideanSpace.real_norm_sq_eq ξ
  have h3 : ∑ i, (ξ i) ^ 2 ≤ (∑ i, |ξ i|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |ξ i|)
      (fun i _ => abs_nonneg _)
    simpa only [sq_abs] using this
  rw [← h2] at h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    two_ne_zero).1 h3

/-- The Taylor remainder of the representative of a jet with `n + 2 < 2p`, at base point `x`,
is bounded by the Taylor integral of its `L²` Fourier transform. -/
private theorem jet_remainder_le {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J)
    (hnp : n + 2 < 2 * p) (x y : Euc n) :
    ‖hilbertRep (J []) y - hilbertRep (J []) x - ∑ j, (y - x) j • hilbertRep (J [j]) x‖ ≤
      ∫ ξ, min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) *
        (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖l2Fourier (J []) ξ‖) ∂(volume : Measure (Euc n)) := by
  have hsum : ∑ j, (y - x) j • hilbertRep (J [j]) x = ∑ j, ((y - x) j : ℂ) •
      𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) • l2Fourier (J []) ξ) x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sobolevTaylor_hilbertRep_level_eq hJ hnp j, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hsum, sobolevEmbed_hilbertRep_eq_fourierInv hJ (by omega)]
  exact sobolevTaylor_norm_fourierInv_remainder_le
    (sobolevEmbed_l2Fourier_integrable hJ (by omega)) (jet_integrable_norm_mul hJ hnp) x y

end Jet

/-! ## The Hölder bound of the gradient and the Taylor expansion -/

/-- The first levels are Hölder-1/2 with the top seminorm. For `2p = n + 3`:
`Σⱼ ‖hilbertRep (J [j]) x - hilbertRep (J [j]) y‖² ≤ C ‖x - y‖ E_p`, with `C` depending on `n`
only. This is `jet_holder` for the jets `fun w => J (w ++ [j])` of order `p - 1`. -/
theorem jet_grad_holder (n p : ℕ) (hnp : 2 * p = n + 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin n) → Euc n → H),
      IsHilbertSobolevJet p J → ∀ x y : Euc n,
        ∑ j, ‖hilbertRep (J [j]) x - hilbertRep (J [j]) y‖ ^ 2 ≤
          C * ‖x - y‖ * hardyJetIntegral J p [] := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨C, hC, h⟩ := jet_holder.{u} n q (by omega)
  refine ⟨C, hC, fun H _ _ _ _ _ J hJ x y => ?_⟩
  calc ∑ j, ‖hilbertRep (J [j]) x - hilbertRep (J [j]) y‖ ^ 2
      ≤ ∑ j, C * ‖x - y‖ * hardyJetIntegral (fun z => J (z ++ [j])) q [] :=
        Finset.sum_le_sum fun j _ => by
          simpa only [List.nil_append] using
            h H (fun z => J (z ++ [j])) (hJ.from_component [j] (by simp)) x y
    _ = C * ‖x - y‖ * hardyJetIntegral J (q + 1) [] := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [hardyJetIntegral_append, List.nil_append, hardyJetIntegral]

/-- The little-o Taylor expansion of order one, with one modulus for all base points. For
`2p = n + 3` there is a nondecreasing nonnegative `ω` with `ω r → 0` as `r → 0⁺` such that
`‖rep y - rep x - Σⱼ (y - x)ⱼ • hilbertRep (J [j]) x‖ ≤ ω ‖y - x‖ * ‖y - x‖^{3/2}` for all `x, y`,
where `rep = hilbertRep (J [])`. The modulus depends on `J`. -/
theorem jet_taylor_littleO_at (n p : ℕ) (hnp : 2 * p = n + 3) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (J : List (Fin n) → Euc n → H) (hJ : IsHilbertSobolevJet p J) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ (∀ r, 0 ≤ ω r) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ x y : Euc n,
        ‖hilbertRep (J []) y - hilbertRep (J []) x - ∑ j, (y - x) j • hilbertRep (J [j]) x‖ ≤
          ω ‖y - x‖ * ‖y - x‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hpN : 2 * p = N + 4 := by omega
  obtain ⟨F, hF⟩ : ∃ F : Euc (N + 1) → H, F = ⇑(l2Fourier (J [])) := ⟨_, rfl⟩
  have hFm : AEStronglyMeasurable F (volume : Measure (Euc (N + 1))) :=
    hF ▸ Lp.aestronglyMeasurable _
  have hA : Integrable (fun ξ => ‖ξ‖ * ‖F ξ‖) (volume : Measure (Euc (N + 1))) :=
    hF ▸ jet_integrable_norm_mul hJ (by omega)
  have hW : Integrable (fun ξ => ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2) (volume : Measure (Euc (N + 1))) :=
    hF ▸ jet_fourier_integrable J hJ le_rfl
  have hW0 : ∀ ξ : Euc (N + 1), 0 ≤ ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2 := fun ξ => by positivity
  set A := ∫ ξ, ‖ξ‖ * ‖F ξ‖ ∂(volume : Measure (Euc (N + 1))) with hA_def
  set κ := ∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1))) with hκ_def
  have hA0 : 0 ≤ A := integral_nonneg fun _ => by positivity
  have hκ0 : 0 ≤ κ := integral_nonneg (holderKernel_nonneg N 1)
  obtain ⟨S, hS⟩ : ∃ S : ℝ → Set (Euc (N + 1)), S = fun r => {ξ | 1 < √(√r) * ‖ξ‖} :=
    ⟨_, rfl⟩
  have hSm : ∀ r, MeasurableSet (S r) := fun r => by
    rw [hS]
    exact measurableSet_lt measurable_const (measurable_const.mul measurable_norm)
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun r =>
      ∫ ξ, (S r).indicator (fun ξ => ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2) ξ
        ∂(volume : Measure (Euc (N + 1))) := ⟨_, rfl⟩
  have hT0 : ∀ r, 0 ≤ T r := fun r => by
    rw [hT]
    exact integral_nonneg fun ξ => indicator_nonneg (fun ξ _ => hW0 ξ) ξ
  have hq : Tendsto (fun r : ℝ => √(√r)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0
    simp only [Function.comp_def, Real.sqrt_zero] at this
    exact this
  have hTmono : Monotone T := fun r r' hrr' => by
    rw [hT]
    refine integral_mono (hW.indicator (hSm r)) (hW.indicator (hSm r')) fun ξ => ?_
    refine indicator_le_indicator_of_subset (fun ξ hξ => ?_) (fun ξ => hW0 ξ) ξ
    rw [hS] at hξ ⊢
    simp only [mem_ofPred_eq] at hξ ⊢
    exact hξ.trans_le (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hrr')) (norm_nonneg _))
  have hTlim : Tendsto T (𝓝 0) (𝓝 0) := by
    have hbd : ∀ r, ∀ᵐ ξ ∂(volume : Measure (Euc (N + 1))),
        ‖(S r).indicator (fun ξ => ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2) ξ‖ ≤ ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2 :=
      fun r => ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun ξ _ => hW0 ξ) ξ)]
        exact indicator_le_self' (fun ξ _ => hW0 ξ) ξ
    have hlim : ∀ᵐ ξ ∂(volume : Measure (Euc (N + 1))),
        Tendsto (fun r => (S r).indicator (fun ξ => ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2) ξ) (𝓝 0)
          (𝓝 0) := ae_of_all _ fun ξ => by
      refine tendsto_const_nhds.congr' ?_
      have hc : Tendsto (fun r : ℝ => √(√r) * ‖ξ‖) (𝓝 0) (𝓝 0) := by
        simpa using hq.mul_const ‖ξ‖
      filter_upwards [hc.eventually (gt_mem_nhds zero_lt_one)] with r hr
      rw [indicator_of_notMem]
      rw [hS]
      simp only [mem_ofPred_eq, not_lt]
      exact hr.le
    have := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure (Euc (N + 1)))) (l := 𝓝 (0 : ℝ))
      (F := fun r ξ => (S r).indicator (fun ξ => ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2) ξ)
      (f := fun _ => (0 : ℝ)) (fun ξ => ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2)
      (Eventually.of_forall fun r => (hW.indicator (hSm r)).aestronglyMeasurable)
      (Eventually.of_forall hbd) hW hlim
    rw [hT]
    simpa using this
  refine ⟨fun r => 8 * Real.pi ^ 2 * A * √(√r) + √(64 * Real.pi ^ 4 * κ * T r), ?_, ?_, ?_, ?_⟩
  · intro r r' hrr'
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hrr')) (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTmono hrr') (by positivity)))
  · intro r
    positivity
  · have := (hq.const_mul (8 * Real.pi ^ 2 * A)).add ((hTlim.const_mul (64 * Real.pi ^ 4 * κ)).sqrt)
    simp only [mul_zero, Real.sqrt_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  intro x y
  rcases eq_or_ne y x with rfl | hxy
  · simp
  have hh : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨q, hqd⟩ : ∃ q, q = √(√‖y - x‖) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hqd]
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hh)
  have hq4 : ‖y - x‖ = q ^ 4 := by
    have h2 : q ^ 2 = √‖y - x‖ := by rw [hqd, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, h2, Real.sq_sqrt hh.le]
  have h32 : ‖y - x‖ ^ (3 / 2 : ℝ) = q ^ 6 := by
    rw [hq4, ← Real.rpow_natCast q 4, ← Real.rpow_mul hq0.le]
    norm_num
  have hr := jet_remainder_le hJ (by omega) x y
  rw [← hF] at hr
  obtain ⟨G, hG⟩ : ∃ G : Euc (N + 1) → H, G = (S ‖y - x‖).indicator F := ⟨_, rfl⟩
  have hGm : AEStronglyMeasurable G (volume : Measure (Euc (N + 1))) :=
    hG ▸ hFm.indicator (hSm _)
  have hG1 : Integrable (fun ξ => ‖ξ‖ * ‖G ξ‖) (volume : Measure (Euc (N + 1))) := by
    refine hA.mono' ((continuous_norm.aestronglyMeasurable).mul hGm.norm)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hG]
    exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (norm_nonneg _)
  have hGW : ∀ ξ, ‖ξ‖ ^ (2 * p) * ‖G ξ‖ ^ 2 =
      (S ‖y - x‖).indicator (fun ξ => ‖ξ‖ ^ (2 * p) * ‖F ξ‖ ^ 2) ξ := fun ξ => by
    by_cases hξ : ξ ∈ S ‖y - x‖ <;> simp [hG, hξ]
  have hGp : Integrable (fun ξ => ‖ξ‖ ^ (2 * p) * ‖G ξ‖ ^ 2) (volume : Measure (Euc (N + 1))) := by
    simp_rw [hGW]
    exact hW.indicator (hSm _)
  have hhigh := taylor_integral_sq_le hpN hGm hGp hh
  have hTeq : ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖G ξ‖ ^ 2 ∂(volume : Measure (Euc (N + 1))) = T ‖y - x‖ := by
    simp_rw [hGW]
    rw [hT]
  rw [hTeq] at hhigh
  have i1 := taylor_integrand_integrable hFm hA (norm_nonneg (y - x))
  have i3 := taylor_integrand_integrable hGm hG1 (norm_nonneg (y - x))
  have i2 : Integrable (fun ξ => 8 * Real.pi ^ 2 * q ^ 7 * (‖ξ‖ * ‖F ξ‖))
      (volume : Measure (Euc (N + 1))) := hA.const_mul _
  have hpt : ∀ ξ : Euc (N + 1),
      min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) * (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖F ξ‖) ≤
        8 * Real.pi ^ 2 * q ^ 7 * (‖ξ‖ * ‖F ξ‖) +
          min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) * (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖G ξ‖) :=
    fun ξ => by
    by_cases hξ : ξ ∈ S ‖y - x‖
    · have hGF : G ξ = F ξ := by simp [hG, hξ]
      rw [hGF]
      have : 0 ≤ 8 * Real.pi ^ 2 * q ^ 7 * (‖ξ‖ * ‖F ξ‖) := by positivity
      linarith
    · have hG0 : G ξ = 0 := by simp [hG, hξ]
      have hle : q * ‖ξ‖ ≤ 1 := by
        rw [hS] at hξ
        simp only [mem_ofPred_eq, not_lt] at hξ
        rw [hqd]
        exact hξ
      rw [hG0, norm_zero, mul_zero, mul_zero, add_zero]
      calc min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) * (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖F ξ‖)
          ≤ (2 * Real.pi * ‖y - x‖ * ‖ξ‖) * (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖F ξ‖) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 8 * Real.pi ^ 2 * q ^ 7 * (‖ξ‖ * ‖F ξ‖) * (q * ‖ξ‖) := by
            rw [hq4]
            ring
        _ ≤ 8 * Real.pi ^ 2 * q ^ 7 * (‖ξ‖ * ‖F ξ‖) * 1 :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := mul_one _
  have hsplit : ∫ ξ, min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) *
      (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖F ξ‖) ∂(volume : Measure (Euc (N + 1))) ≤
        8 * Real.pi ^ 2 * q ^ 7 * A + ∫ ξ, min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) *
          (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖G ξ‖) ∂(volume : Measure (Euc (N + 1))) := by
    have i23 : Integrable (fun ξ => 8 * Real.pi ^ 2 * q ^ 7 * (‖ξ‖ * ‖F ξ‖) +
        min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) * (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖G ξ‖))
        (volume : Measure (Euc (N + 1))) := i2.add i3
    refine (integral_mono i1 i23 hpt).trans_eq ?_
    rw [integral_add i2 i3, integral_const_mul]
  have hX0 : 0 ≤ ∫ ξ, min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) *
      (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖G ξ‖) ∂(volume : Measure (Euc (N + 1))) :=
    integral_nonneg fun ξ => mul_nonneg (le_min zero_le_two (by positivity)) (by positivity)
  have hX : ∫ ξ, min 2 (2 * Real.pi * ‖y - x‖ * ‖ξ‖) *
      (4 * Real.pi * ‖y - x‖ * ‖ξ‖ * ‖G ξ‖) ∂(volume : Measure (Euc (N + 1))) ≤
        q ^ 6 * √(64 * Real.pi ^ 4 * κ * T ‖y - x‖) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ q ^ 6), ← Real.sqrt_mul (by positivity)]
    refine (Real.le_sqrt hX0 (by positivity [hT0 ‖y - x‖])).2 (hhigh.trans_eq ?_)
    rw [hq4]
    ring
  calc _ ≤ _ := hr
    _ ≤ 8 * Real.pi ^ 2 * q ^ 7 * A + q ^ 6 * √(64 * Real.pi ^ 4 * κ * T ‖y - x‖) :=
        hsplit.trans (add_le_add le_rfl hX)
    _ = (8 * Real.pi ^ 2 * A * √(√‖y - x‖) + √(64 * Real.pi ^ 4 * κ * T ‖y - x‖)) *
        ‖y - x‖ ^ (3 / 2 : ℝ) := by
      rw [h32, ← hqd]
      ring

end ThermalCrystals.Ground
