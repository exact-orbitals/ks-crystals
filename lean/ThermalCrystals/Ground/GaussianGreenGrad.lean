module

public import ThermalCrystals.Ground.GaussianGreen

/-!
# First-order Gaussian Green identity for periodic lifts

For a direction `v` and the Gaussian `k_r`, write `∂_v k_r = -(⟪v,x⟫/r²) k_r` (`gaussGrad`) and
`∂_v² k_r = (⟪v,x⟫²/r⁴ - |v|²/r²) k_r` (`gaussHess`). If a cell function `j` is the derivative
of `ρ` in direction `v` in the sense of Fourier coefficients, then on physical space
`∫ ∂_v k_r(x) j(c + x) dx = -∫ ∂_v² k_r(x) ρ(c + x) dx` (`integral_gaussGrad_lift`).

The proof differentiates the Gaussian Fourier transform along a line in frequency space, under
the integral sign, to obtain the transforms of `⟪v,x⟫ k_r` and `⟪v,x⟫² k_r`, and then uses the
Fourier representation `integral_gauss_lift_eq_tsum` of Gaussian weights against periodic lifts.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Complex
open scoped ENNReal Real InnerProductSpace

namespace ThermalCrystals.Ground

/-- `(1 + |x|²) k_r ≤ (1 + 8r²) k_{4r}`. -/
theorem one_add_sq_mul_gaussKernel_le {r : ℝ} (hr : 0 < r) (x : Phys) :
    (1 + ‖x‖ ^ 2) * gaussKernel r x ≤ (1 + 8 * r ^ 2) * gaussKernel (4 * r) x := by
  have h1 := norm_gaussKernel_deriv_le hr
    (show r ∈ Ioo (r / 2) (2 * r) from ⟨by linarith, by linarith⟩) x
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := gaussKernel_pos r x; positivity)] at h1
  have hk := gaussKernel_mono hr (show r ≤ 4 * r by linarith) x
  have h2 : ‖x‖ ^ 2 * gaussKernel r x ≤ 8 * r ^ 2 * gaussKernel (4 * r) x := by
    have hr3 : 0 < r ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left h1 hr3.le
    have e1 : r ^ 3 * (‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) = ‖x‖ ^ 2 * gaussKernel r x := by
      field_simp
    have e2 : r ^ 3 * (8 / r * gaussKernel (4 * r) x) = 8 * r ^ 2 * gaussKernel (4 * r) x := by
      field_simp
    linarith
  nlinarith

theorem norm_le_one_add_sq (x : Phys) : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Differentiation of a Fourier transform along a line in frequency space, under the
integral sign. -/
theorem hasDerivAt_fourier_line {φ : Phys → ℝ} (hφ : Continuous φ) {R B : ℝ} (hR : 0 < R)
    (hb : ∀ x, (1 + ‖x‖) * |φ x| ≤ B * gaussKernel R x) (ξ v : Phys) :
    HasDerivAt (fun t : ℝ => ∫ x : Phys, (φ x : ℂ) *
        cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ))))
      (∫ x : Phys, (φ x : ℂ) * (-I * (⟪v, x⟫_ℝ : ℂ)) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) 0 := by
  have hφb : ∀ x, |φ x| ≤ B * gaussKernel R x := fun x =>
    le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg x])) (hb x)
  have hint : Integrable (fun x : Phys => B * gaussKernel R x) :=
    (integrable_gaussKernel hR).const_mul B
  have hph : ∀ (t : ℝ) (x : Phys),
      ‖cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ)))‖ = 1 := by
    intro t x
    rw [Complex.norm_exp]
    simp
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun x : Phys => (φ x : ℂ) *
        cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ)))) volume := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  have hmeas' : AEStronglyMeasurable (fun x : Phys => (φ x : ℂ) * (-I * (⟪v, x⟫_ℝ : ℂ)) *
        cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + ((0 : ℝ) : ℂ) * (⟪v, x⟫_ℝ : ℂ)))) volume := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  have hint0 : Integrable (fun x : Phys => (φ x : ℂ) *
        cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + ((0 : ℝ) : ℂ) * (⟪v, x⟫_ℝ : ℂ)))) := by
    refine hint.mono' (hmeas 0) (ae_of_all _ fun x => ?_)
    rw [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hφb x
  have hbound : ∀ᵐ x : Phys, ∀ t ∈ Ioo (-1 : ℝ) 1,
      ‖(φ x : ℂ) * (-I * (⟪v, x⟫_ℝ : ℂ)) *
          cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ)))‖ ≤
        ‖v‖ * (B * gaussKernel R x) := by
    refine ae_of_all _ fun x t _ => ?_
    rw [norm_mul, norm_mul, hph, mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm v x
    have h3 : |φ x| * |⟪v, x⟫_ℝ| ≤ ‖v‖ * ((1 + ‖x‖) * |φ x|) := by
      calc |φ x| * |⟪v, x⟫_ℝ| ≤ |φ x| * (‖v‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ ‖v‖ * ((1 + ‖x‖) * |φ x|) := by
            nlinarith [abs_nonneg (φ x), norm_nonneg v, norm_nonneg x,
              mul_nonneg (abs_nonneg (φ x)) (norm_nonneg v)]
    exact h3.trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  have hdiff : ∀ᵐ x : Phys, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (φ x : ℂ) *
          cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (s : ℂ) * (⟪v, x⟫_ℝ : ℂ))))
        ((φ x : ℂ) * (-I * (⟪v, x⟫_ℝ : ℂ)) *
          cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ)))) t := by
    refine ae_of_all _ fun x t _ => ?_
    have hg : HasDerivAt (fun s : ℝ => -I * ((⟪ξ, x⟫_ℝ : ℂ) + (s : ℂ) * (⟪v, x⟫_ℝ : ℂ)))
        (-I * (⟪v, x⟫_ℝ : ℂ)) t := by
      have := (((hasDerivAt_id t).ofReal_comp.mul_const (⟪v, x⟫_ℝ : ℂ)).const_add
        (⟪ξ, x⟫_ℝ : ℂ)).const_mul (-I)
      simpa using this
    have := hg.cexp.const_mul (φ x : ℂ)
    convert this using 1
    ring
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (x : Phys) => (φ x : ℂ) *
      cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ))))
    (F' := fun (t : ℝ) (x : Phys) => (φ x : ℂ) * (-I * (⟪v, x⟫_ℝ : ℂ)) *
      cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ))))
    (x₀ := 0) (s := Ioo (-1 : ℝ) 1) (bound := fun x => ‖v‖ * (B * gaussKernel R x))
    (Ioo_mem_nhds (by norm_num) (by norm_num)) (Eventually.of_forall hmeas) hint0 hmeas' hbound
    (hint.const_mul _) hdiff
  simpa using hD.2

/-- The Gaussian transform along the line `ξ + t v`. -/
theorem integral_gauss_fourier_line {r : ℝ} (hr : 0 < r) (ξ v : Phys) (t : ℝ) :
    ∫ x : Phys, (gaussKernel r x : ℂ) * cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ))) =
      ((gaussConst * r ^ 3 *
        Real.exp (-(r ^ 2 * (‖ξ‖ ^ 2 + 2 * t * ⟪ξ, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2)) / 2) : ℝ) : ℂ) := by
  have h := integral_gauss_fourier hr (ξ + t • v)
  have hn : ‖ξ + t • v‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * t * ⟪ξ, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hn] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [inner_add_left, real_inner_smul_left]
  push_cast
  ring_nf

/-- **Fourier transform of `⟪v,x⟫ k_r`.** -/
theorem integral_coord_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ v : Phys) :
    ∫ x : Phys, ((⟪v, x⟫_ℝ * gaussKernel r x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      -I * ((r ^ 2 * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) *
        ((gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
  rw [real_inner_comm]
  have hbφ : ∀ x, (1 + ‖x‖) * |gaussKernel r x| ≤
      (2 * (1 + 8 * r ^ 2)) * gaussKernel (4 * r) x := by
    intro x
    rw [abs_of_pos (gaussKernel_pos r x)]
    have h1 := one_add_sq_mul_gaussKernel_le hr x
    have h2 := norm_le_one_add_sq x
    have hk := gaussKernel_pos r x
    nlinarith
  have hD := hasDerivAt_fourier_line (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (by positivity : (0 : ℝ) < 4 * r) hbφ ξ v
  set a := ⟪ξ, v⟫_ℝ
  set q := ‖ξ‖ ^ 2
  set b := ‖v‖ ^ 2
  have hF : HasDerivAt (fun t : ℝ => ((gaussConst * r ^ 3 *
        Real.exp (-(r ^ 2 * (q + 2 * t * a + t ^ 2 * b)) / 2) : ℝ) : ℂ))
      (((gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * q) / 2) * (-(r ^ 2 * a)) : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(r ^ 2 * (q + 2 * t * a + t ^ 2 * b)) / 2)
        (-(r ^ 2 * (2 * a + 2 * 0 * b)) / 2) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 * a)).const_add q).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const b)).const_mul (r ^ 2) |>.neg.div_const 2
      convert this using 1
      · funext t; simp only [id, Pi.neg_apply, Pi.add_apply]; ring
      · simp
    have h2 := (h1.exp.const_mul (gaussConst * r ^ 3)).ofReal_comp
    convert h2 using 1
    simp
    ring
  have hev : (fun t : ℝ => ∫ x : Phys, (gaussKernel r x : ℂ) *
        cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ)))) =ᶠ[nhds 0]
      fun t : ℝ => ((gaussConst * r ^ 3 *
        Real.exp (-(r ^ 2 * (q + 2 * t * a + t ^ 2 * b)) / 2) : ℝ) : ℂ) :=
    Eventually.of_forall fun t => integral_gauss_fourier_line hr ξ v t
  have key := hD.unique (hF.congr_of_eventuallyEq hev)
  have hL : ∫ x : Phys, (gaussKernel r x : ℂ) * (-I * (⟪v, x⟫_ℝ : ℂ)) *
      cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      -I * ∫ x : Phys, ((⟪v, x⟫_ℝ * gaussKernel r x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    push_cast
    ring
  rw [hL] at key
  set X := ∫ x : Phys, ((⟪v, x⟫_ℝ * gaussKernel r x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))
  push_cast at key ⊢
  linear_combination I * key + X * Complex.I_sq

/-- Derivative at `t = 0` of the Gaussian transform along a line, in closed form. -/
theorem hasDerivAt_gaussLine (r q a b : ℝ) :
    HasDerivAt (fun t : ℝ => gaussConst * r ^ 3 *
        Real.exp (-(r ^ 2 * (q + 2 * t * a + t ^ 2 * b)) / 2))
      (gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * q) / 2) * (-(r ^ 2 * a))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => -(r ^ 2 * (q + 2 * t * a + t ^ 2 * b)) / 2)
      (-(r ^ 2 * (2 * a + 2 * 0 * b)) / 2) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 * a)).const_add q).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const b)).const_mul (r ^ 2) |>.neg.div_const 2
    convert this using 1
    · funext t; simp only [id, Pi.neg_apply, Pi.add_apply]; ring
    · simp
  convert h1.exp.const_mul (gaussConst * r ^ 3) using 1
  simp
  ring

/-- **Fourier transform of `⟪v,x⟫² k_r`.** -/
theorem integral_coord_sq_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ v : Phys) :
    ∫ x : Phys, ((⟪v, x⟫_ℝ ^ 2 * gaussKernel r x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      ((r ^ 2 * (‖v‖ ^ 2 - r ^ 2 * ⟪v, ξ⟫_ℝ ^ 2) : ℝ) : ℂ) *
        ((gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
  rw [real_inner_comm ξ v]
  have hbφ : ∀ x, (1 + ‖x‖) * |⟪v, x⟫_ℝ * gaussKernel r x| ≤
      (2 * ‖v‖ * (1 + 8 * r ^ 2)) * gaussKernel (4 * r) x := by
    intro x
    rw [abs_mul, abs_of_pos (gaussKernel_pos r x)]
    have h1 := one_add_sq_mul_gaussKernel_le hr x
    have h2 := norm_le_one_add_sq x
    have h3 := abs_real_inner_le_norm v x
    have hk := gaussKernel_pos r x
    have hx := norm_nonneg x
    have hv := norm_nonneg v
    calc (1 + ‖x‖) * (|⟪v, x⟫_ℝ| * gaussKernel r x)
        ≤ (1 + ‖x‖) * (‖v‖ * ‖x‖ * gaussKernel r x) := by gcongr
      _ = ‖v‖ * ((‖x‖ + ‖x‖ ^ 2) * gaussKernel r x) := by ring
      _ ≤ ‖v‖ * (2 * ((1 + ‖x‖ ^ 2) * gaussKernel r x)) := by
          refine mul_le_mul_of_nonneg_left ?_ hv
          nlinarith [mul_le_mul_of_nonneg_right h2 hk.le]
      _ ≤ ‖v‖ * (2 * ((1 + 8 * r ^ 2) * gaussKernel (4 * r) x)) := by gcongr
      _ = _ := by ring
  have hD := hasDerivAt_fourier_line (φ := fun x => ⟪v, x⟫_ℝ * gaussKernel r x)
    (by unfold gaussKernel; fun_prop) (by positivity : (0 : ℝ) < 4 * r) hbφ ξ v
  set a := ⟪ξ, v⟫_ℝ
  set q := ‖ξ‖ ^ 2
  set b := ‖v‖ ^ 2
  set G : ℝ → ℝ := fun t => gaussConst * r ^ 3 *
    Real.exp (-(r ^ 2 * (q + 2 * t * a + t ^ 2 * b)) / 2) with hG
  have hF : HasDerivAt (fun t : ℝ => -I * ((r ^ 2 * (a + t * b) * G t : ℝ) : ℂ))
      (-I * ((r ^ 2 * b * G 0 + r ^ 2 * a * (G 0 * (-(r ^ 2 * a))) : ℝ) : ℂ)) 0 := by
    have hG0 : G 0 = gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * q) / 2) := by simp [hG]
    have h1 : HasDerivAt (fun t : ℝ => r ^ 2 * (a + t * b)) (r ^ 2 * b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).const_mul (r ^ 2)
    have h2 := h1.mul (hasDerivAt_gaussLine r q a b)
    have h3 := h2.ofReal_comp.const_mul (-I)
    refine HasDerivAt.congr_deriv
      (f := fun t : ℝ => -I * ((r ^ 2 * (a + t * b) * G t : ℝ) : ℂ)) h3 ?_
    rw [hG0]
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  have hline : ∀ t : ℝ, ∫ x : Phys, ((⟪v, x⟫_ℝ * gaussKernel r x : ℝ) : ℂ) *
      cexp (-I * ((⟪ξ, x⟫_ℝ : ℂ) + (t : ℂ) * (⟪v, x⟫_ℝ : ℂ))) =
      -I * ((r ^ 2 * (a + t * b) * G t : ℝ) : ℂ) := by
    intro t
    have h := integral_coord_gauss_fourier hr (ξ + t • v) v
    have hn : ‖ξ + t • v‖ ^ 2 = q + 2 * t * a + t ^ 2 * b := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hi : ⟪v, ξ + t • v⟫_ℝ = a + t * b := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    rw [hn, hi] at h
    rw [show -I * ((r ^ 2 * (a + t * b) * G t : ℝ) : ℂ) =
      -I * ((r ^ 2 * (a + t * b) : ℝ) : ℂ) * ((gaussConst * r ^ 3 *
        Real.exp (-(r ^ 2 * (q + 2 * t * a + t ^ 2 * b)) / 2) : ℝ) : ℂ) by
      simp only [hG]; push_cast; ring, ← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_add_left, real_inner_smul_left]
    push_cast
    ring_nf
  have key := hD.unique (hF.congr_of_eventuallyEq (Eventually.of_forall hline))
  have hL : ∫ x : Phys, ((⟪v, x⟫_ℝ * gaussKernel r x : ℝ) : ℂ) * (-I * (⟪v, x⟫_ℝ : ℂ)) *
      cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      -I * ∫ x : Phys, ((⟪v, x⟫_ℝ ^ 2 * gaussKernel r x : ℝ) : ℂ) *
        cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    push_cast
    ring
  rw [hL] at key
  have hI : -I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have key' := mul_left_cancel₀ hI key
  rw [key']
  have hG0 : G 0 = gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * q) / 2) := by simp [hG]
  rw [hG0]
  push_cast
  ring

/-- The first directional derivative of the Gaussian, `∂_v k_r = -(⟪v,x⟫/r²) k_r`. -/
def gaussGrad (v : Phys) (r : ℝ) (x : Phys) : ℝ := -(⟪v, x⟫_ℝ / r ^ 2) * gaussKernel r x

/-- The second directional derivative of the Gaussian,
`∂_v² k_r = (⟪v,x⟫²/r⁴ - |v|²/r²) k_r`. -/
def gaussHess (v : Phys) (r : ℝ) (x : Phys) : ℝ :=
  (⟪v, x⟫_ℝ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2) * gaussKernel r x

theorem integrable_coord_sq_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ v : Phys) :
    Integrable (fun x : Phys => ((⟪v, x⟫_ℝ ^ 2 * gaussKernel r x : ℝ) : ℂ) *
      cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) := by
  refine ((integrable_gaussKernel (r := 4 * r) (by positivity)).const_mul
    (‖v‖ ^ 2 * (1 + 8 * r ^ 2))).mono' ?_ (ae_of_all _ fun x => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    unfold gaussKernel
    fun_prop
  · rw [norm_mul, Complex.norm_exp]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, neg_zero, Real.exp_zero,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (gaussKernel_pos r x), abs_of_nonneg (sq_nonneg _)]
    have h1 := one_add_sq_mul_gaussKernel_le hr x
    have h3 := abs_real_inner_le_norm v x
    have h4 : ⟪v, x⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
      have : ⟪v, x⟫_ℝ ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      nlinarith [sq_nonneg ‖v‖]
    have hk := gaussKernel_pos r x
    calc ⟪v, x⟫_ℝ ^ 2 * gaussKernel r x ≤ ‖v‖ ^ 2 * (1 + ‖x‖ ^ 2) * gaussKernel r x := by
          gcongr
      _ = ‖v‖ ^ 2 * ((1 + ‖x‖ ^ 2) * gaussKernel r x) := by ring
      _ ≤ ‖v‖ ^ 2 * ((1 + 8 * r ^ 2) * gaussKernel (4 * r) x) := by gcongr
      _ = _ := by ring

/-- `∫ ∂_v k_r(x) e^{-iξ·x} dx = i ⟪v,ξ⟫ ∫ k_r(x) e^{-iξ·x} dx`. -/
theorem integral_gaussGrad_fourier {r : ℝ} (hr : 0 < r) (ξ v : Phys) :
    ∫ x : Phys, (gaussGrad v r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      I * (⟪v, ξ⟫_ℝ : ℂ) * ∫ x : Phys, (gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) := by
  have he : ∀ x : Phys, (gaussGrad v r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      ((-(1 / r ^ 2) : ℝ) : ℂ) * (((⟪v, x⟫_ℝ * gaussKernel r x : ℝ) : ℂ) *
        cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) := by
    intro x
    simp only [gaussGrad]
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_coord_gauss_fourier hr, integral_gauss_fourier hr]
  have hr0 : r ≠ 0 := hr.ne'
  push_cast
  field_simp

/-- `∫ ∂_v² k_r(x) e^{-iξ·x} dx = -⟪v,ξ⟫² ∫ k_r(x) e^{-iξ·x} dx`. -/
theorem integral_gaussHess_fourier {r : ℝ} (hr : 0 < r) (ξ v : Phys) :
    ∫ x : Phys, (gaussHess v r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      -((⟪v, ξ⟫_ℝ ^ 2 : ℝ) : ℂ) *
        ∫ x : Phys, (gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) := by
  have he : ∀ x : Phys, (gaussHess v r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      ((1 / r ^ 4 : ℝ) : ℂ) * (((⟪v, x⟫_ℝ ^ 2 * gaussKernel r x : ℝ) : ℂ) *
        cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) -
      ((‖v‖ ^ 2 / r ^ 2 : ℝ) : ℂ) * ((gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) := by
    intro x
    simp only [gaussHess]
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub ((integrable_coord_sq_gauss_fourier hr ξ v).const_mul _)
      ((integrable_gauss_fourier hr ξ).const_mul _), integral_const_mul, integral_const_mul,
    integral_coord_sq_gauss_fourier hr, integral_gauss_fourier hr]
  have hr0 : r ≠ 0 := hr.ne'
  push_cast
  field_simp
  ring

/-! ## Directional Gaussian weights against periodic lifts -/

section GradLift

variable (L : Lattice)

theorem modeMomentum_neg (n : Fin 3 → ℤ) : modeMomentum L (-n) = -modeMomentum L n := by
  have hm : L.momentum 0 (-n) = -L.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  rw [modeMomentum, modeMomentum, hm, WithLp.toLp_neg]

theorem liftCoeff_gaussGrad (c v : Phys) {r : ℝ} (hr : 0 < r) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => (gaussGrad v r (y - c) : ℂ)) n =
      (I * (⟪v, modeMomentum L n⟫_ℝ : ℂ)) * liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n := by
  rw [liftCoeff_shift L c (gaussGrad v r), liftCoeff_shift L c (gaussKernel r),
    integral_gaussGrad_fourier hr]
  ring

theorem liftCoeff_gaussHess (c v : Phys) {r : ℝ} (hr : 0 < r) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => (gaussHess v r (y - c) : ℂ)) n =
      -((⟪v, modeMomentum L n⟫_ℝ ^ 2 : ℝ) : ℂ) *
        liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n := by
  rw [liftCoeff_shift L c (gaussHess v r), liftCoeff_shift L c (gaussKernel r),
    integral_gaussHess_fourier hr]
  ring

theorem summable_sq_liftCoeff_gauss (c : Phys) {r : ℝ} (hr : 0 < r) :
    Summable fun n => ‖modeMomentum L n‖ ^ 2 *
      ‖liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n‖ := by
  refine (summable_liftCoeff_gaussLap L c hr).congr fun n => ?_
  rw [liftCoeff_gaussLap L c hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show L.lapSymbol n = -‖modeMomentum L n‖ ^ 2 by rw [norm_modeMomentum_sq]; ring, abs_neg,
    abs_of_nonneg (sq_nonneg _)]

theorem summable_liftCoeff_gaussGrad (c v : Phys) {r : ℝ} (hr : 0 < r) :
    Summable fun n => ‖liftCoeff L (fun y => (gaussGrad v r (y - c) : ℂ)) n‖ := by
  refine (((summable_liftCoeff_gauss L c hr).add (summable_sq_liftCoeff_gauss L c hr)).mul_left
    ‖v‖).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [liftCoeff_gaussGrad L c v hr, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm v (modeMomentum L n)
  have h2 := norm_le_one_add_sq (modeMomentum L n)
  have hg := norm_nonneg (liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n)
  have hv := norm_nonneg v
  calc |⟪v, modeMomentum L n⟫_ℝ| * ‖liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n‖
      ≤ (‖v‖ * (1 + ‖modeMomentum L n‖ ^ 2)) *
          ‖liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n‖ := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hv)
    _ = _ := by ring

theorem summable_liftCoeff_gaussHess (c v : Phys) {r : ℝ} (hr : 0 < r) :
    Summable fun n => ‖liftCoeff L (fun y => (gaussHess v r (y - c) : ℂ)) n‖ := by
  refine ((summable_sq_liftCoeff_gauss L c hr).mul_left (‖v‖ ^ 2)).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  rw [liftCoeff_gaussHess L c v hr, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  have h1 := abs_real_inner_le_norm v (modeMomentum L n)
  have h2 : ⟪v, modeMomentum L n⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖modeMomentum L n‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ⟪v, modeMomentum L n⟫_ℝ ^ 2 * ‖liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n‖
      ≤ (‖v‖ ^ 2 * ‖modeMomentum L n‖ ^ 2) *
          ‖liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n‖ := by gcongr
    _ = _ := by ring

end GradLift

theorem norm_gaussGrad_le (c v : Phys) {r : ℝ} (hr : 0 < r) (y : Phys) :
    ‖(gaussGrad v r (y - c) : ℂ)‖ ≤
      (‖v‖ * (1 + 8 * r ^ 2) / r ^ 2) * gaussKernel (4 * r) (y - c) := by
  set x := y - c
  rw [Complex.norm_real, Real.norm_eq_abs, gaussGrad, abs_mul, abs_neg, abs_div,
    abs_of_pos (gaussKernel_pos r x), abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]
  have h1 := abs_real_inner_le_norm v x
  have h2 := norm_le_one_add_sq x
  have h3 := one_add_sq_mul_gaussKernel_le hr x
  have hk := gaussKernel_pos r x
  have hv := norm_nonneg v
  have h : |⟪v, x⟫_ℝ| * gaussKernel r x ≤ ‖v‖ * ((1 + 8 * r ^ 2) * gaussKernel (4 * r) x) := by
    calc |⟪v, x⟫_ℝ| * gaussKernel r x ≤ (‖v‖ * (1 + ‖x‖ ^ 2)) * gaussKernel r x := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hv)
      _ = ‖v‖ * ((1 + ‖x‖ ^ 2) * gaussKernel r x) := by ring
      _ ≤ _ := by gcongr
  rw [show |⟪v, x⟫_ℝ| / r ^ 2 * gaussKernel r x = (|⟪v, x⟫_ℝ| * gaussKernel r x) / r ^ 2 by ring,
    show ‖v‖ * (1 + 8 * r ^ 2) / r ^ 2 * gaussKernel (4 * r) x =
      (‖v‖ * ((1 + 8 * r ^ 2) * gaussKernel (4 * r) x)) / r ^ 2 by ring]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem norm_gaussHess_le (c v : Phys) {r : ℝ} (hr : 0 < r) (y : Phys) :
    ‖(gaussHess v r (y - c) : ℂ)‖ ≤
      (‖v‖ ^ 2 * (1 / r ^ 4 + 1 / r ^ 2) * (1 + 8 * r ^ 2)) * gaussKernel (4 * r) (y - c) := by
  set x := y - c
  rw [Complex.norm_real, Real.norm_eq_abs, gaussHess, abs_mul, abs_of_pos (gaussKernel_pos r x)]
  have h1 := abs_real_inner_le_norm v x
  have h3 := one_add_sq_mul_gaussKernel_le hr x
  have hk := gaussKernel_pos r x
  have hsq : ⟪v, x⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    have : ⟪v, x⟫_ℝ ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg ‖v‖]
  have hr2 : 0 < r ^ 2 := by positivity
  have hr4 : 0 < r ^ 4 := by positivity
  have habs : |⟪v, x⟫_ℝ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2| ≤
      ‖v‖ ^ 2 * (1 / r ^ 4 + 1 / r ^ 2) * (1 + ‖x‖ ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have e1 : ⟪v, x⟫_ℝ ^ 2 / r ^ 4 ≤ ‖v‖ ^ 2 * (1 + ‖x‖ ^ 2) / r ^ 4 :=
      div_le_div_of_nonneg_right hsq hr4.le
    have e2 : ‖v‖ ^ 2 / r ^ 2 ≤ ‖v‖ ^ 2 * (1 + ‖x‖ ^ 2) / r ^ 2 :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _)
        (by linarith [sq_nonneg ‖x‖])) hr2.le
    calc ⟪v, x⟫_ℝ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2
        ≤ ‖v‖ ^ 2 * (1 + ‖x‖ ^ 2) / r ^ 4 + ‖v‖ ^ 2 * (1 + ‖x‖ ^ 2) / r ^ 2 := add_le_add e1 e2
      _ = _ := by ring
  calc |⟪v, x⟫_ℝ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2| * gaussKernel r x
      ≤ ‖v‖ ^ 2 * (1 / r ^ 4 + 1 / r ^ 2) * (1 + ‖x‖ ^ 2) * gaussKernel r x := by gcongr
    _ = ‖v‖ ^ 2 * (1 / r ^ 4 + 1 / r ^ 2) * ((1 + ‖x‖ ^ 2) * gaussKernel r x) := by ring
    _ ≤ ‖v‖ ^ 2 * (1 / r ^ 4 + 1 / r ^ 2) * ((1 + 8 * r ^ 2) * gaussKernel (4 * r) x) := by
        gcongr
    _ = _ := by ring

/-- **First-order Gaussian Green identity.** If `j` is the derivative of `ρ` in direction `v`
in the sense of Fourier coefficients on the cell (`ĵ(n) = i ⟪v, p_n⟫ ρ̂(n)`), then against the
Gaussian at any physical centre `c`,
`∫ ∂_v k_r(x) j(c + x) dx = -∫ ∂_v² k_r(x) ρ(c + x) dx`. -/
theorem integral_gaussGrad_lift (L : Lattice) {ρ j : Cell → ℝ} (hρ : Integrable ρ μcell)
    (hj : Integrable j μcell) (v : Phys)
    (hcoeff : ∀ n, coeff (fun θ => (j θ : ℂ)) n =
      (I * (⟪v, modeMomentum L n⟫_ℝ : ℂ)) * coeff (fun θ => (ρ θ : ℂ)) n)
    (c : Phys) {r : ℝ} (hr : 0 < r) :
    ∫ x : Phys, gaussGrad v r x * L.lift j (c + x) =
      -∫ x : Phys, gaussHess v r x * L.lift ρ (c + x) := by
  have h4r : 0 < 4 * r := by linarith
  have hmeas1 : AEStronglyMeasurable (fun y : Phys => (gaussGrad v r (y - c) : ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    unfold gaussGrad gaussKernel; fun_prop
  have hmeas2 : AEStronglyMeasurable (fun y : Phys => (gaussHess v r (y - c) : ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    unfold gaussHess gaussKernel; fun_prop
  have hjC : Integrable (fun θ => (j θ : ℂ)) μcell := hj.ofReal
  have hρC : Integrable (fun θ => (ρ θ : ℂ)) μcell := hρ.ofReal
  have e1 := integral_gauss_lift_eq_tsum L c h4r (by positivity) hmeas1 (norm_gaussGrad_le c v hr)
    (summable_liftCoeff_gaussGrad L c v hr) hjC
  have e2 := integral_gauss_lift_eq_tsum L c h4r (by positivity) hmeas2 (norm_gaussHess_le c v hr)
    (summable_liftCoeff_gaussHess L c v hr) hρC
  have hsum : (∑' n, liftCoeff L (fun y => (gaussGrad v r (y - c) : ℂ)) n *
      coeff (fun θ => (j θ : ℂ)) (-n)) =
      -∑' n, liftCoeff L (fun y => (gaussHess v r (y - c) : ℂ)) n *
        coeff (fun θ => (ρ θ : ℂ)) (-n) := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [hcoeff, liftCoeff_gaussGrad L c v hr, liftCoeff_gaussHess L c v hr, modeMomentum_neg,
      inner_neg_right]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hC : ((∫ x : Phys, gaussGrad v r x * L.lift j (c + x) : ℝ) : ℂ) =
      ((-∫ x : Phys, gaussHess v r x * L.lift ρ (c + x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal]
    have t1 : ∫ x : Phys, ((gaussGrad v r x * L.lift j (c + x) : ℝ) : ℂ) =
        ∫ y : Phys, (gaussGrad v r (y - c) : ℂ) * L.lift (fun θ => (j θ : ℂ)) y := by
      conv_rhs => rw [← integral_add_left_eq_self _ c]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [add_sub_cancel_left, Lattice.lift]
      push_cast
      ring
    have t2 : ∫ x : Phys, ((gaussHess v r x * L.lift ρ (c + x) : ℝ) : ℂ) =
        ∫ y : Phys, (gaussHess v r (y - c) : ℂ) * L.lift (fun θ => (ρ θ : ℂ)) y := by
      conv_rhs => rw [← integral_add_left_eq_self _ c]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [add_sub_cancel_left, Lattice.lift]
      push_cast
      ring
    rw [t1, t2, e1, e2, hsum]
  exact_mod_cast hC

end ThermalCrystals.Ground
