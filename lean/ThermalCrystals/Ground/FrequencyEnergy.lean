import ThermalCrystals.Ground.NuclearFormBound
import ThermalCrystals.Ground.GaussTails
import ThermalCrystals.Ground.ColumnChartGradient
import ThermalCrystals.SharedCountCalibratedPoleCore

/-!
# Gaussian energy, pole moment and the frequency

Steps (4) and (5) of the frequency ceiling. Throughout
`S = Λ.supercell l hl`, `k_r = gaussKernel r`, `c` a physical centre, `x` the chart coordinate,
`n = rellichDensity`, `T = rellichKinetic`, `S = rellichStress` (all at `greenProjection S (c + x)`),
`M = (E.gaussMass c r).toReal`, `N = frequency (fun s => (E.gaussMass c s).toReal) r`,
`E(r) = E.gaussEnergy c r = ∫ ∑ₐ ‖∂ₐ(k_r^{1/2} F)‖²`, `Z = centreCharge M c`,
`J = ∫ k_r n/‖x‖`, `Q = ∫_{B(0, a/24)} k_r chartCount`.

* (4) `GroundCell.freqEnergy_identities`: `∫ k_r (T + 2S) = M N / r²` and
  `E(r) = M (N + 3/2)/(2r²) - 2 ∫ k_r S` (the library's `GroundCell.gauss_rellich`,
  `GroundCell.gaussEnergy_eq_stress`, restated with `greenProjection`);
  `GroundCell.freqEnergy_frequency_add_nonneg`: `0 ≤ N + 3/2`.
* `GroundCell.freqEnergy_integrable_pole`: `k_r n/‖x‖` and `k_r n/‖x‖²` are integrable and
  `J² ≤ M ∫ k_r n/‖x‖²` (Cauchy–Schwarz), at every `r > 0`.
* (5) `freqEnergy_energy_upper` (per ensemble: `GroundCell.freqEnergy_energy_le`): with the
  constant `D` of Prop N (`nuclear_form_lower`), a cutoff profile `χ₀` (continuous,
  `0 ≤ χ₀ ≤ 1`, `0` off `B_1`) and the chart weight `ω = k_r χ₀(x/(a/24))` of `frequency_derivative_lower`,
  `E(r) ≤ M (N + 3/2)/(2r²) + 2 Z J + 2 (D/a²) Q + 2 |∫ (k_r - ω) S|`, and the same divided
  by `M`. `GroundCell.freqEnergy_integrable_chartCount` makes `Q` an honest integral.
  The last term is the signed stress tail of `frequency_derivative_lower` (2); it is not bounded here (a stress tail
  needs the weak Laplacian against the tail weight, BINDING item 7).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-! ## (4): the Gaussian identities and the frequency floor -/

section Identities

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **Gaussian Rellich and energy identities.** `∫ k_r (T + 2S) = M N / r²` and `E(r) = M (N + 3/2)/(2 r²) - 2 ∫ k_r S`
(the library's `GroundCell.gauss_rellich` and `GroundCell.gaussEnergy_eq_stress`). -/
theorem GroundCell.freqEnergy_identities (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) :
    (∫ x : Phys, gaussKernel r x *
        (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) +
          2 * E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))) =
      (E.gaussMass c r).toReal * frequency (fun s => (E.gaussMass c s).toReal) r / r ^ 2 ∧
    E.gaussEnergy c r =
      (E.gaussMass c r).toReal * (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) /
          (2 * r ^ 2) -
        2 * ∫ x : Phys, gaussKernel r x *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) := by
  refine ⟨E.gauss_rellich c hr, ?_⟩
  rw [E.gaussEnergy_eq_stress c hr]
  have hr0 : r ≠ 0 := hr.ne'
  have h : ∫ x : Phys, gaussKernel r x * (Λ.supercell l hl).lift E.rellichStress (c + x) =
      ∫ x : Phys, gaussKernel r x *
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) := rfl
  rw [h]
  field_simp
  ring

/-- The frequency floor at the Gaussian mass of the column: `0 ≤ N + 3/2`. -/
theorem GroundCell.freqEnergy_frequency_add_nonneg (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) : 0 ≤ frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2 := by
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  have h := frequency_ge_neg_three_halves (E.hasDerivAt_gaussMass c hr)
    (integral_nonneg fun x => mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (gaussKernel_pos r x).le) (E.rellichDensity_nonneg _)) hpos hr
  linarith

end Identities

/-! ## The chart weight of the Hardy step -/

/-- The chart weight `ψ(y - c) k_r(y - c)^{1/2}` of the Hardy step, written with
`k_r^{1/2}(x) = exp(-|x|²/(4r²))`. -/
private def freqEnergyCutoff (ψ : Phys → ℝ) (c : Phys) (r : ℝ) (y : Phys) : ℝ :=
  ψ (y - c) * Real.exp (-(‖y - c‖ ^ 2) / (4 * r ^ 2))

private theorem freqEnergy_coord_eq_inner (w : Phys) (a : Fin 3) :
    w a = ⟪w, GroundCell.physBasis a⟫_ℝ := by
  rw [real_inner_comm, GroundCell.inner_physBasis]

/-- `k_r = (exp(-|x|²/(4r²)))²`. -/
private theorem freqEnergy_gaussKernel_eq_sq (r : ℝ) (x : Phys) :
    gaussKernel r x = Real.exp (-(‖x‖ ^ 2) / (4 * r ^ 2)) ^ 2 := by
  rw [gaussKernel, pow_two (Real.exp _), ← Real.exp_add]
  congr 1
  ring

/-- `k_r^{1/2} = exp(-|x|²/(4r²))`. -/
private theorem freqEnergy_sqrt_gaussKernel (r : ℝ) (x : Phys) :
    Real.sqrt (gaussKernel r x) = Real.exp (-(‖x‖ ^ 2) / (4 * r ^ 2)) := by
  rw [freqEnergy_gaussKernel_eq_sq, Real.sqrt_sq (Real.exp_pos _).le]

/-- The coordinates of the gradient of the chart weight at `c + x`:
`∂ₐ(ψ k_r^{1/2}) = k_r^{1/2} (∂ₐψ - ψ xₐ/(2r²))`. -/
private theorem freqEnergy_gradient_cutoff {ψ : Phys → ℝ} (hψ : Differentiable ℝ ψ) (c : Phys)
    (r : ℝ) (x : Phys) (a : Fin 3) :
    gradient (freqEnergyCutoff ψ c r) (c + x) a =
      Real.exp (-(‖x‖ ^ 2) / (4 * r ^ 2)) *
        (fderiv ℝ ψ x (GroundCell.physBasis a) - ψ x * (x a / (2 * r ^ 2))) := by
  have h1 : HasFDerivAt (fun y : Phys => ψ (y - c)) (fderiv ℝ ψ x) (c + x) := by
    rw [hasFDerivAt_comp_sub]
    simpa using (hψ x).hasFDerivAt
  have h2 := ((((hasFDerivAt_id (c + x)).sub_const c).norm_sq).const_mul
    (-(4 * r ^ 2)⁻¹)).exp
  have h := h1.mul h2
  rw [freqEnergy_coord_eq_inner, gradient, InnerProductSpace.toDual_symm_apply]
  have he : freqEnergyCutoff ψ c r = (fun y : Phys => ψ (y - c)) *
      fun y => Real.exp (-(4 * r ^ 2)⁻¹ * ‖id y - c‖ ^ 2) := by
    funext y; simp only [freqEnergyCutoff, Pi.mul_apply, id]; ring_nf
  rw [he, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id]
  rw [add_sub_cancel_left, real_inner_comm, GroundCell.inner_physBasis]
  ring_nf

/-- The value of the chart weight at `c + x`. -/
private theorem freqEnergy_cutoff_apply (ψ : Phys → ℝ) (c : Phys) (r : ℝ) (x : Phys) :
    freqEnergyCutoff ψ c r (c + x) = ψ x * Real.exp (-(‖x‖ ^ 2) / (4 * r ^ 2)) := by
  simp only [freqEnergyCutoff, add_sub_cancel_left]

/-! ## Pointwise algebra of the Hardy step -/

/-- `‖p (g D - s g F) + g q F‖² ≤ ‖g D - s g F‖² + g² (2|q| ‖D‖ ‖F‖ + 2 |s| |q| ‖F‖² + q² ‖F‖²)`
for `|p| ≤ 1`, `g ≥ 0`. -/
private theorem freqEnergy_norm_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p g : ℝ} (q s : ℝ) (F D : H) (hp : |p| ≤ 1) (hg : 0 ≤ g) :
    ‖p • (g • D - (s * g) • F) + (g * q) • F‖ ^ 2 ≤
      ‖g • D - (s * g) • F‖ ^ 2 +
        g ^ 2 * (2 * |q| * ‖D‖ * ‖F‖ + 2 * |s| * |q| * ‖F‖ ^ 2 + q ^ 2 * ‖F‖ ^ 2) := by
  set B := ‖g • D - (s * g) • F‖
  have hB0 : 0 ≤ B := norm_nonneg _
  have hF0 := norm_nonneg F
  have hD0 := norm_nonneg D
  have hA : ‖p • (g • D - (s * g) • F) + (g * q) • F‖ ≤ B + g * |q| * ‖F‖ := by
    calc ‖p • (g • D - (s * g) • F) + (g * q) • F‖
        ≤ ‖p • (g • D - (s * g) • F)‖ + ‖(g * q) • F‖ := norm_add_le _ _
      _ = |p| * B + g * |q| * ‖F‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
      _ ≤ B + g * |q| * ‖F‖ := by nlinarith [abs_nonneg q]
  have hB : B ≤ g * ‖D‖ + |s| * g * ‖F‖ := by
    calc B ≤ ‖g • D‖ + ‖(s * g) • F‖ := norm_sub_le _ _
      _ = g * ‖D‖ + |s| * g * ‖F‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
  have hA0 := norm_nonneg (p • (g • D - (s * g) • F) + (g * q) • F)
  have hq := abs_nonneg q
  have hs := abs_nonneg s
  have h1 : ‖p • (g • D - (s * g) • F) + (g * q) • F‖ ^ 2 ≤ (B + g * |q| * ‖F‖) ^ 2 :=
    pow_le_pow_left₀ hA0 hA 2
  have h2 : 2 * B * (g * |q| * ‖F‖) ≤ 2 * (g * ‖D‖ + |s| * g * ‖F‖) * (g * |q| * ‖F‖) := by
    have : 0 ≤ g * |q| * ‖F‖ := by positivity
    nlinarith
  have h3 : (B + g * |q| * ‖F‖) ^ 2 = B ^ 2 + 2 * B * (g * |q| * ‖F‖) + g ^ 2 * q ^ 2 * ‖F‖ ^ 2 := by
    rw [show (B + g * |q| * ‖F‖) ^ 2 = B ^ 2 + 2 * B * (g * |q| * ‖F‖) + g ^ 2 * |q| ^ 2 * ‖F‖ ^ 2
      by ring, sq_abs]
  nlinarith

/-! ## The Hardy integrand at one chart point -/

namespace GroundCell

section Pointwise

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- One coordinate of the Hardy integrand of `ψ k_r^{1/2} F` at `c + x`, against the
corresponding coordinate of the Gaussian energy integrand:
`‖∂ₐχ F + χ ∂ₐF‖² ≤ ‖∂ₐ(k_r^{1/2} F)‖² + k_r (2|∂ₐψ| ‖∂ₐF‖ ‖F‖ + 2 |xₐ/(2r²)| |∂ₐψ| ‖F‖² + (∂ₐψ)² ‖F‖²)`. -/
private theorem freqEnergy_hardy_term_le (E : GroundCell M l hl) (c : Phys) (r : ℝ)
    {ψ : Phys → ℝ} (hψ : Differentiable ℝ ψ) (x : Phys) (hp : |ψ x| ≤ 1) (a : Fin 3) :
    ‖gradient (freqEnergyCutoff ψ c r) (c + x) a • (Λ.supercell l hl).lift E.column (c + x) +
        freqEnergyCutoff ψ c r (c + x) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2 ≤
      ‖((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x) -
          ((x a / (2 * r ^ 2) * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) •
            (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 +
        gaussKernel r x * (2 * |fderiv ℝ ψ x (physBasis a)| *
            ‖(Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ *
            ‖(Λ.supercell l hl).lift E.column (c + x)‖ +
          2 * |x a / (2 * r ^ 2)| * |fderiv ℝ ψ x (physBasis a)| *
            ‖(Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 +
          fderiv ℝ ψ x (physBasis a) ^ 2 * ‖(Λ.supercell l hl).lift E.column (c + x)‖ ^ 2) := by
  set F := (Λ.supercell l hl).lift E.column (c + x)
  set D := (Λ.supercell l hl).lift (E.columnGrad a) (c + x)
  set g := Real.exp (-(‖x‖ ^ 2) / (4 * r ^ 2))
  set q := fderiv ℝ ψ x (physBasis a)
  set s := x a / (2 * r ^ 2)
  have hg : 0 ≤ g := (Real.exp_pos _).le
  have hV : gradient (freqEnergyCutoff ψ c r) (c + x) a • F +
      freqEnergyCutoff ψ c r (c + x) • D = ψ x • (g • D - (s * g) • F) + (g * q) • F := by
    rw [freqEnergy_gradient_cutoff hψ c r x a, freqEnergy_cutoff_apply]
    module
  have hG : ((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) • D -
      ((s * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) • F = g • D - (s * g) • F := by
    rw [freqEnergy_sqrt_gaussKernel, Complex.coe_smul, Complex.coe_smul]
    rfl
  have hk : gaussKernel r x = g ^ 2 := freqEnergy_gaussKernel_eq_sq r x
  rw [hV, hG, hk]
  exact freqEnergy_norm_sq_le q s F D hp hg

/-- The extra term of `freqEnergy_hardy_term_le` vanishes inside `B_{ρ/2}` and is at most
`k_r (G' ‖∂ₐF‖² + (G' + G' ρ/r² + G'²) ‖F‖²)` outside, when `‖∇ψ‖ ≤ G'` and `∇ψ = 0` off
`B_ρ \ B_{ρ/2}`. -/
private theorem freqEnergy_extra_le {ρ G' r : ℝ} (hρ : 0 ≤ ρ) (hG' : 0 ≤ G') (hr : 0 < r)
    {ψ : Phys → ℝ} (hdG : ∀ z, ‖fderiv ℝ ψ z‖ ≤ G')
    (hdin : ∀ z, ‖z‖ < ρ / 2 → fderiv ℝ ψ z = 0) (hdout : ∀ z, ρ < ‖z‖ → fderiv ℝ ψ z = 0)
    (x : Phys) (a : Fin 3) (k d f : ℝ) (hk : 0 ≤ k) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    k * (2 * |fderiv ℝ ψ x (physBasis a)| * d * f +
        2 * |x a / (2 * r ^ 2)| * |fderiv ℝ ψ x (physBasis a)| * f ^ 2 +
        fderiv ℝ ψ x (physBasis a) ^ 2 * f ^ 2) ≤
      if ρ / 2 ≤ ‖x‖ then k * (G' * d ^ 2 + (G' + G' * ρ / r ^ 2 + G' ^ 2) * f ^ 2) else 0 := by
  set q := fderiv ℝ ψ x (physBasis a)
  split_ifs with hx
  · have hq : |q| ≤ G' := by
      calc |q| = ‖fderiv ℝ ψ x (physBasis a)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ ψ x‖ * ‖physBasis a‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ G' := by rw [norm_physBasis, mul_one]; exact hdG x
    have hq0 := abs_nonneg q
    have hxq : ‖x‖ * |q| ≤ ρ * G' := by
      rcases le_or_gt ‖x‖ ρ with h | h
      · exact mul_le_mul h hq hq0 (by linarith)
      · have : q = 0 := by simp [q, hdout x h]
        rw [this, abs_zero, mul_zero]
        nlinarith
    have hs : |x a / (2 * r ^ 2)| ≤ ‖x‖ / (2 * r ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r ^ 2)]
      have := PiLp.norm_apply_le x a
      rw [Real.norm_eq_abs] at this
      exact div_le_div_of_nonneg_right this (by positivity)
    have h1 : 2 * |q| * d * f ≤ G' * (d ^ 2 + f ^ 2) := by
      have : 2 * d * f ≤ d ^ 2 + f ^ 2 := by nlinarith [sq_nonneg (d - f)]
      nlinarith [mul_nonneg hd hf]
    have h2 : 2 * |x a / (2 * r ^ 2)| * |q| ≤ G' * ρ / r ^ 2 := by
      have hr2 : 0 < r ^ 2 := by positivity
      calc 2 * |x a / (2 * r ^ 2)| * |q| ≤ 2 * (‖x‖ / (2 * r ^ 2)) * |q| := by gcongr
        _ = ‖x‖ * |q| / r ^ 2 := by field_simp
        _ ≤ ρ * G' / r ^ 2 := by gcongr
        _ = G' * ρ / r ^ 2 := by ring
    have h3 : q ^ 2 ≤ G' ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ hq0 hq 2
    have hf2 := sq_nonneg f
    have : 2 * |q| * d * f + 2 * |x a / (2 * r ^ 2)| * |q| * f ^ 2 + q ^ 2 * f ^ 2 ≤
        G' * d ^ 2 + (G' + G' * ρ / r ^ 2 + G' ^ 2) * f ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h2 hf2, mul_le_mul_of_nonneg_right h3 hf2]
    exact mul_le_mul_of_nonneg_left this hk
  · have : q = 0 := by simp [q, hdin x (not_le.mp hx)]
    simp [this]

/-- **Hardy integrand bound at one chart point.**
`∑ₐ ‖∂ₐχ F + χ ∂ₐF‖² ≤ ∑ₐ ‖∂ₐ(k_r^{1/2} F)‖² + 1_{‖x‖ ≥ ρ/2} B_r k_r (n + T)` with
`B_r = 3 (G' + G'² + G' ρ/r²)`. -/
private theorem freqEnergy_hardy_sum_le (E : GroundCell M l hl) (c : Phys) {ρ G' r : ℝ}
    (hρ : 0 ≤ ρ) (hG' : 0 ≤ G') (hr : 0 < r) {ψ : Phys → ℝ} (hψ : Differentiable ℝ ψ)
    (hψ1 : ∀ z, |ψ z| ≤ 1) (hdG : ∀ z, ‖fderiv ℝ ψ z‖ ≤ G')
    (hdin : ∀ z, ‖z‖ < ρ / 2 → fderiv ℝ ψ z = 0) (hdout : ∀ z, ρ < ‖z‖ → fderiv ℝ ψ z = 0)
    (x : Phys) :
    ∑ a : Fin 3, ‖gradient (freqEnergyCutoff ψ c r) (c + x) a •
          (Λ.supercell l hl).lift E.column (c + x) +
        freqEnergyCutoff ψ c r (c + x) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2 ≤
      ∑ a : Fin 3, ‖((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) •
            (Λ.supercell l hl).lift (E.columnGrad a) (c + x) -
          ((x a / (2 * r ^ 2) * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) •
            (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 +
        {x : Phys | ρ / 2 ≤ ‖x‖}.indicator (fun x => 3 * (G' + G' ^ 2 + G' * ρ / r ^ 2) *
          (gaussKernel r x *
            (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x))) x := by
  set F := (Λ.supercell l hl).lift E.column (c + x)
  set D := fun a => (Λ.supercell l hl).lift (E.columnGrad a) (c + x)
  have hk := (gaussKernel_pos r x).le
  have hterm (a : Fin 3) := (freqEnergy_hardy_term_le E c r hψ x (hψ1 x) a).trans
    (add_le_add le_rfl (freqEnergy_extra_le hρ hG' hr hdG hdin hdout x a (gaussKernel r x) ‖D a‖
      ‖F‖ hk (norm_nonneg _) (norm_nonneg _)))
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  have hnT : (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) =
      ‖F‖ ^ 2 + ∑ a : Fin 3, ‖D a‖ ^ 2 := rfl
  by_cases hx : ρ / 2 ≤ ‖x‖
  · simp only [hx, ite_true, Set.indicator_of_mem (show x ∈ {x : Phys | ρ / 2 ≤ ‖x‖} from hx)]
    rw [hnT, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    have hT : 0 ≤ ∑ a : Fin 3, ‖D a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF := sq_nonneg ‖F‖
    have hc : 0 ≤ G' * ρ / r ^ 2 := by positivity
    have hG3 : G' ≤ 3 * (G' + G' ^ 2 + G' * ρ / r ^ 2) := by nlinarith [sq_nonneg G']
    have h1 := mul_le_mul_of_nonneg_right hG3 (mul_nonneg hk hT)
    rw [nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg hk hF]
  · simp only [hx, ite_false, Finset.sum_const_zero, Set.indicator_of_notMem
      (show x ∉ {x : Phys | ρ / 2 ≤ ‖x‖} from hx), le_refl]

end Pointwise

end GroundCell

/-! ## Integrability of the Gaussian energy integrand -/

/-- The periodic lift is evaluation at the projection. -/
private theorem freqEnergy_lift_eq {β : Type*} (S : Lattice) (f : Cell → β) (y : Phys) :
    S.lift f y = f (greenProjection S y) := rfl

/-- A strongly measurable cell function has a strongly measurable shifted periodic lift. -/
private theorem freqEnergy_sm_lift {β : Type*} [TopologicalSpace β] (S : Lattice) (c : Phys)
    {f : Cell → β} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x : Phys => S.lift f (c + x)) :=
  hf.comp_measurable ((PhysicalSpectator.measurable_greenProjection S).comp
    (measurable_const_add c))

/-- `‖x‖² k_r n` is integrable. -/
theorem GroundCell.freqEnergy_integrable_sq_density {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => ‖x‖ ^ 2 * gaussKernel r x *
      (Λ.supercell l hl).lift E.rellichDensity (c + x)) volume :=
  integrable_gauss_mul_lift (Λ.supercell l hl) c (show 0 < 4 * r by linarith)
    (by positivity : (0 : ℝ) ≤ 1 + 8 * r ^ 2) (φ := fun x => ‖x‖ ^ 2 * gaussKernel r x)
    (by unfold gaussKernel; fun_prop)
    (fun x => by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_pos r x).le)]
      have h := one_add_sq_mul_gaussKernel_le hr x
      nlinarith [gaussKernel_pos r x])
    (E.rellich_isLaplacian).1

/-- `‖g D - s g F‖² ≤ 2 g² ‖D‖² + 2 s² g² ‖F‖²` for `g ≥ 0`. -/
private theorem freqEnergy_norm_sq_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : ℝ} (s : ℝ) (F D : H) (hg : 0 ≤ g) :
    ‖g • D - (s * g) • F‖ ^ 2 ≤ 2 * g ^ 2 * ‖D‖ ^ 2 + 2 * s ^ 2 * g ^ 2 * ‖F‖ ^ 2 := by
  have hB : ‖g • D - (s * g) • F‖ ≤ g * ‖D‖ + |s| * g * ‖F‖ := by
    calc ‖g • D - (s * g) • F‖ ≤ ‖g • D‖ + ‖(s * g) • F‖ := norm_sub_le _ _
      _ = g * ‖D‖ + |s| * g * ‖F‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
  have h0 := norm_nonneg (g • D - (s * g) • F)
  have h1 := pow_le_pow_left₀ h0 hB 2
  have e : (|s| * g * ‖F‖) ^ 2 = s ^ 2 * g ^ 2 * ‖F‖ ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have h2 : (g * ‖D‖ + |s| * g * ‖F‖) ^ 2 ≤ 2 * g ^ 2 * ‖D‖ ^ 2 + 2 * s ^ 2 * g ^ 2 * ‖F‖ ^ 2 := by
    nlinarith [sq_nonneg (g * ‖D‖ - |s| * g * ‖F‖)]
  linarith

/-- The integrand of the Gaussian energy `GroundCell.gaussEnergy` is integrable. -/
theorem GroundCell.freqEnergy_integrable_gaussEnergy {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => ∑ a : Fin 3,
      ‖((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x) -
        ((x a / (2 * r ^ 2) * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) •
          (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2) (volume : Measure Phys) := by
  have iT := integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) E.integrable_rellichKinetic_μcell
  have iN := E.freqEnergy_integrable_sq_density c hr
  refine ((iT.const_mul 2).add (iN.const_mul (3 / (2 * r ^ 4)))).mono' ?_ (ae_of_all _ fun x => ?_)
  · refine (Finset.stronglyMeasurable_fun_sum _ fun a _ => ?_).aestronglyMeasurable
    have h1 : Continuous fun x : Phys => ((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) := by
      unfold gaussKernel; fun_prop
    have h2 : Continuous fun x : Phys =>
        ((x a / (2 * r ^ 2) * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) := by
      unfold gaussKernel; fun_prop
    exact ((h1.stronglyMeasurable.smul
      (freqEnergy_sm_lift (Λ.supercell l hl) c (E.columnGrad_stronglyMeasurable a))).sub
      (h2.stronglyMeasurable.smul
        (freqEnergy_sm_lift (Λ.supercell l hl) c E.column_stronglyMeasurable))).norm.pow 2
  · have hg : 0 ≤ Real.sqrt (gaussKernel r x) := Real.sqrt_nonneg _
    have hg2 : Real.sqrt (gaussKernel r x) ^ 2 = gaussKernel r x :=
      Real.sq_sqrt (gaussKernel_pos r x).le
    have hk := (gaussKernel_pos r x).le
    have hxa (a : Fin 3) : (x a / (2 * r ^ 2)) ^ 2 ≤ ‖x‖ ^ 2 / (4 * r ^ 4) := by
      have h := PiLp.norm_apply_le x a
      rw [Real.norm_eq_abs] at h
      have h' : (x a) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [div_pow, mul_pow, ← pow_mul]
      norm_num
      exact div_le_div_of_nonneg_right h' (by positivity)
    have hterm (a : Fin 3) :
        ‖((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x) -
          ((x a / (2 * r ^ 2) * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) •
            (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 ≤
        2 * gaussKernel r x * ‖(Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2 +
          2 * (‖x‖ ^ 2 / (4 * r ^ 4)) * gaussKernel r x *
            ‖(Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 := by
      rw [Complex.coe_smul, Complex.coe_smul]
      refine (freqEnergy_norm_sq_sub_le (x a / (2 * r ^ 2)) _ _ hg).trans ?_
      rw [hg2]
      have := mul_le_mul_of_nonneg_right (hxa a)
        (mul_nonneg hk (sq_nonneg ‖(Λ.supercell l hl).lift E.column (c + x)‖))
      nlinarith
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine (Finset.sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [Pi.add_apply, Lattice.lift, GroundCell.rellichKinetic, GroundCell.rellichDensity]
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    ring

/-! ## (6): the Hardy step at a fixed cutoff -/

/-- The weight `k_r n/‖x‖²` at `c + x` is measurable. -/
private theorem freqEnergy_aesm_pole {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (r : ℝ) {w : Phys → ℝ} (hw : Measurable w) :
    AEStronglyMeasurable (fun x : Phys => gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / w x)
      (volume : Measure Phys) := by
  have hk : Continuous fun x : Phys => gaussKernel r x := by unfold gaussKernel; fun_prop
  exact ((hk.measurable.mul (E.measurable_rellichDensity.comp
    ((PhysicalSpectator.measurable_greenProjection _).comp (measurable_const_add c)))).div
      hw).aestronglyMeasurable

/-- **Core of (6) at a fixed cutoff.** For a smooth bump `ψ` with `0 ≤ ψ ≤ 1`, `ψ = 1` on
`B_{ρ/2}`, `ψ = 0` off `B_ρ`, `‖∇ψ‖ ≤ G'`, and `B_ρ(c)` inside one chart of the supercell:
`k_r n/‖x‖²` is integrable and
`∫ k_r n/‖x‖² ≤ 4 E(r) + (4 B_r + 4/ρ²) ∫_{‖x‖ ≥ ρ/2} k_r (n + T)`,
`B_r = 3 (G' + G'² + G' ρ/r²)`. -/
private theorem GroundCell.freqEnergy_pole_core {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (b : Fin 3 → ℝ)
    {ρ G' r : ℝ} (hρ : 0 < ρ) (hG' : 0 ≤ G') (hr : 0 < r) {ψ : Phys → ℝ}
    (hψs : ContDiff ℝ ∞ ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψ1 : ∀ z, ψ z ≤ 1)
    (hψin : ∀ z, ‖z‖ ≤ ρ / 2 → ψ z = 1) (hψout : ∀ z, ρ ≤ ‖z‖ → ψ z = 0)
    (hdG : ∀ z, ‖fderiv ℝ ψ z‖ ≤ G')
    (hb : closedBall c ρ ⊆ hardyChartRegion (Λ.supercell l hl) b) :
    Integrable (fun x : Phys => gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2)
      (volume : Measure Phys) ∧
    ∫ x : Phys, gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2 ≤
      4 * E.gaussEnergy c r + (4 * (3 * (G' + G' ^ 2 + G' * ρ / r ^ 2)) + 4 / ρ ^ 2) *
        ∫ x in {x : Phys | ρ / 2 ≤ ‖x‖}, gaussKernel r x *
          (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) := by
  -- the derivative of the bump vanishes inside `B_{ρ/2}` and outside `B_ρ`
  have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
  have hdin : ∀ z, ‖z‖ < ρ / 2 → fderiv ℝ ψ z = 0 := by
    intro z hz
    have hev : ψ =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
        fun w hw => hψin w (le_of_lt hw)
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hdout : ∀ z, ρ < ‖z‖ → fderiv ℝ ψ z = 0 := by
    intro z hz
    have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        fun w hw => hψout w (le_of_lt hw)
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hψa : ∀ z, |ψ z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [hψ0 z], hψ1 z⟩
  -- the chart weight is smooth with compact support inside the chart
  have hχs : ContDiff ℝ ∞ (freqEnergyCutoff ψ c r) := by
    unfold freqEnergyCutoff
    have h1 : ContDiff ℝ ∞ (fun y : Phys => ‖y - c‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact (hψs.comp (contDiff_id.sub contDiff_const)).mul ((h1.neg.div_const _).exp)
  have hχz : ∀ y, y ∉ closedBall c ρ → freqEnergyCutoff ψ c r y = 0 := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    simp only [freqEnergyCutoff, hψout (y - c) hy.le, zero_mul]
  have hχc : HasCompactSupport (freqEnergyCutoff ψ c r) :=
    HasCompactSupport.intro (isCompact_closedBall c ρ) hχz
  have hχin : tsupport (freqEnergyCutoff ψ c r) ⊆ hardyChartRegion (Λ.supercell l hl) b :=
    (closure_minimal (fun y hy => by_contra fun h => (Function.mem_support.mp hy) (hχz y h))
      isClosed_closedBall).trans hb
  -- Hilbert-valued Hardy for `χ F`, pole at `c`
  have hf := E.column_chart_memLp b _ hχs hχc hχin
  have hg := E.column_chartGradient_memLp b _ hχs hχc hχin
  have hw := E.column_chart_weakGradient b _ hχs hχc hχin
  have hHi := hardy_hilbert_integrable c hf hg hw
  have hH := hardy_hilbert_integral c hf hg hw
  -- the left side in chart coordinates
  have hpt : ∀ x : Phys,
      ‖freqEnergyCutoff ψ c r (c + x) • (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 /
          ‖c + x - c‖ ^ 2 =
        ψ x ^ 2 * (gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2) := by
    intro x
    rw [norm_smul, freqEnergy_cutoff_apply, add_sub_cancel_left, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_pow, ← freqEnergy_gaussKernel_eq_sq]
    simp only [GroundCell.rellichDensity, Lattice.lift, greenProjection, id]
    ring
  have iψ : Integrable (fun x : Phys => ψ x ^ 2 * (gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2))
      (volume : Measure Phys) :=
    (hHi.comp_add_left c).congr (ae_of_all _ hpt)
  have eL : ∫ y : Phys, ‖freqEnergyCutoff ψ c r y • (Λ.supercell l hl).lift E.column y‖ ^ 2 /
      ‖y - c‖ ^ 2 = ∫ x : Phys, ψ x ^ 2 * (gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2) := by
    rw [← integral_add_left_eq_self (fun y : Phys =>
      ‖freqEnergyCutoff ψ c r y • (Λ.supercell l hl).lift E.column y‖ ^ 2 / ‖y - c‖ ^ 2) c]
    exact integral_congr_ae (ae_of_all _ hpt)
  -- the right side in chart coordinates
  have iV : Integrable (fun x : Phys => ∑ a : Fin 3,
      ‖gradient (freqEnergyCutoff ψ c r) (c + x) a • (Λ.supercell l hl).lift E.column (c + x) +
        freqEnergyCutoff ψ c r (c + x) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2)
      (volume : Measure Phys) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ =>
      (memLp_two_iff_integrable_sq_norm (hg a).aestronglyMeasurable).1 (hg a)
    exact (h.comp_add_left c).congr (ae_of_all _ fun x => by simp only)
  have eR : ∫ y : Phys, ∑ a : Fin 3,
      ‖gradient (freqEnergyCutoff ψ c r) y a • (Λ.supercell l hl).lift E.column y +
        freqEnergyCutoff ψ c r y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ ^ 2 =
      ∫ x : Phys, ∑ a : Fin 3,
      ‖gradient (freqEnergyCutoff ψ c r) (c + x) a • (Λ.supercell l hl).lift E.column (c + x) +
        freqEnergyCutoff ψ c r (c + x) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2 :=
    (integral_add_left_eq_self (fun y : Phys => ∑ a : Fin 3,
      ‖gradient (freqEnergyCutoff ψ c r) y a • (Λ.supercell l hl).lift E.column y +
        freqEnergyCutoff ψ c r y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ ^ 2) c).symm
  rw [eL, eR] at hH
  -- the right side against the Gaussian energy and the tail
  set B := 3 * (G' + G' ^ 2 + G' * ρ / r ^ 2) with hB
  have hA : MeasurableSet {x : Phys | ρ / 2 ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have iTail := E.integrable_gauss_lift_tail c hr
  have iG := E.freqEnergy_integrable_gaussEnergy c hr
  have iInd : Integrable ({x : Phys | ρ / 2 ≤ ‖x‖}.indicator (fun x => B * (gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x))))
      (volume : Measure Phys) := (iTail.const_mul B).indicator hA
  have hRle : ∫ x : Phys, ∑ a : Fin 3,
      ‖gradient (freqEnergyCutoff ψ c r) (c + x) a • (Λ.supercell l hl).lift E.column (c + x) +
        freqEnergyCutoff ψ c r (c + x) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2 ≤
      E.gaussEnergy c r + B * ∫ x in {x : Phys | ρ / 2 ≤ ‖x‖}, gaussKernel r x *
          (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) := by
    refine (integral_mono iV (iG.add iInd) fun x =>
      freqEnergy_hardy_sum_le E c hρ.le hG' hr hψd hψa hdG hdin hdout x).trans (le_of_eq ?_)
    rw [integral_add' iG iInd, integral_indicator hA, integral_const_mul]
    rfl
  -- the full pole integral
  have hpole : ∀ x : Phys, gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2 ≤
      ψ x ^ 2 * (gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2) +
      {x : Phys | ρ / 2 ≤ ‖x‖}.indicator (fun x => 4 / ρ ^ 2 * (gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x))) x := by
    intro x
    have hk := (gaussKernel_pos r x).le
    have hn := E.rellichDensity_nonneg (greenProjection (Λ.supercell l hl) (c + x))
    have hT := E.rellichKinetic_nonneg (greenProjection (Λ.supercell l hl) (c + x))
    by_cases hx : ρ / 2 ≤ ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {x : Phys | ρ / 2 ≤ ‖x‖} from hx)]
      have hx2 : ρ ^ 2 / 4 ≤ ‖x‖ ^ 2 := by nlinarith
      have hxp : 0 < ‖x‖ ^ 2 := by nlinarith
      have h1 : gaussKernel r x * E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) /
          ‖x‖ ^ 2 ≤ 4 / ρ ^ 2 * (gaussKernel r x *
            (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x)) := by
        rw [div_le_iff₀ hxp]
        have e : (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) =
            E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) +
              E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) := rfl
        rw [e]
        have h4 : 1 ≤ 4 / ρ ^ 2 * ‖x‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        nlinarith [mul_nonneg hk hn, mul_nonneg hk hT]
      have h2 : 0 ≤ ψ x ^ 2 * (gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2) := by positivity
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ {x : Phys | ρ / 2 ≤ ‖x‖} from hx),
        hψin x (not_le.mp hx).le]
      simp
  have iInd' : Integrable ({x : Phys | ρ / 2 ≤ ‖x‖}.indicator (fun x => 4 / ρ ^ 2 *
      (gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x))))
      (volume : Measure Phys) := (iTail.const_mul _).indicator hA
  have iP : Integrable (fun x : Phys => gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2)
      (volume : Measure Phys) := by
    refine (iψ.add iInd').mono' (freqEnergy_aesm_pole E c r (measurable_norm.pow_const 2)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (gaussKernel_pos r x).le
      (E.rellichDensity_nonneg _)) (sq_nonneg _))]
    exact hpole x
  refine ⟨iP, ?_⟩
  have hfin := integral_mono iP (iψ.add iInd') hpole
  rw [integral_add' iψ iInd', integral_indicator hA, integral_const_mul] at hfin
  have hIA : 0 ≤ ∫ x in {x : Phys | ρ / 2 ≤ ‖x‖}, gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) :=
    setIntegral_nonneg hA fun x _ => mul_nonneg (gaussKernel_pos r x).le
      (add_nonneg (E.rellichDensity_nonneg _) (E.rellichKinetic_nonneg _))
  nlinarith

/-! ## (6): integrability, Cauchy–Schwarz and the uniform Hardy bound -/

/-- A smooth bump at scale `ρ`: `0 ≤ ψ ≤ 1`, `1` on `B_{ρ/2}`, `0` off `B_ρ`, bounded gradient. -/
private theorem freqEnergy_exists_bump {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ψ : Phys → ℝ, ∃ G' ≥ (0 : ℝ), ContDiff ℝ ∞ ψ ∧ (∀ z, 0 ≤ ψ z) ∧ (∀ z, ψ z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ ρ / 2 → ψ z = 1) ∧ (∀ z, ρ ≤ ‖z‖ → ψ z = 0) ∧
      ∀ z, ‖fderiv ℝ ψ z‖ ≤ G' := by
  let f : ContDiffBump (0 : Phys) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  obtain ⟨C, hC⟩ := ((f.contDiff (n := ⊤)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv ℝ)
  refine ⟨f, max C 0, le_max_right _ _, f.contDiff, fun z => f.nonneg, fun z => f.le_one,
    fun z hz => f.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff]),
    fun z hz => f.zero_of_le_dist (by rwa [dist_zero_right]),
    fun z => (hC z).trans (le_max_left _ _)⟩

/-- The chart bump and chart of the Hardy step: a radius `ρ > 0` (depending on the lattice
only) such that every closed ball of radius `ρ` lies in one chart of every supercell. -/
private theorem freqEnergy_chart (Λ : Lattice) :
    ∃ ρ > (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (c : Phys),
      ∃ b, closedBall c ρ ⊆ hardyChartRegion (Λ.supercell l hl) b := by
  obtain ⟨ρ₀, hρ₀, h⟩ := supercell_chart_radius Λ
  refine ⟨ρ₀ / 2, by positivity, fun l hl c => ?_⟩
  obtain ⟨b, hb⟩ := h l hl c
  exact ⟨b, (closedBall_subset_ball (by linarith)).trans hb⟩

/-- `k_r n` is integrable. -/
private theorem GroundCell.freqEnergy_integrable_mass {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))) (volume : Measure Phys) := by
  refine (integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one (φ := gaussKernel r)
    (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul])
    (E.rellich_isLaplacian).1).congr (ae_of_all _ fun x => ?_)
  simp only [freqEnergy_lift_eq]

/-- `t⁻¹ ≤ 1 + (t²)⁻¹`. -/
private theorem freqEnergy_inv_le (t : ℝ) : t⁻¹ ≤ 1 + (t ^ 2)⁻¹ := by
  rw [← inv_pow]
  nlinarith [sq_nonneg (t⁻¹ - 1)]

/-- Cauchy–Schwarz through the discriminant: if `t² f₁ + 2 t f₂ + f₃ ≥ 0` for every `t`, then
`(∫ f₂)² ≤ (∫ f₁)(∫ f₃)`. -/
private theorem freqEnergy_cs_integral {f₁ f₂ f₃ : Phys → ℝ} (i1 : Integrable f₁ (volume : Measure Phys))
    (i2 : Integrable f₂ (volume : Measure Phys)) (i3 : Integrable f₃ (volume : Measure Phys))
    (h : ∀ t x, 0 ≤ t * t * f₁ x + 2 * t * f₂ x + f₃ x) :
    (∫ x, f₂ x) ^ 2 ≤ (∫ x, f₁ x) * ∫ x, f₃ x := by
  have key : ∀ t : ℝ, 0 ≤ (∫ x, f₁ x) * (t * t) + 2 * (∫ x, f₂ x) * t + ∫ x, f₃ x := by
    intro t
    have h0 := integral_nonneg (μ := (volume : Measure Phys)) (h t)
    rw [integral_add (f := fun x => t * t * f₁ x + 2 * t * f₂ x)
      ((i1.const_mul _).add (i2.const_mul _)) i3,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith

/-- **(6) at one ensemble, every radius.** `k_r n/‖x‖` and `k_r n/‖x‖²` are integrable and
`J² ≤ M ∫ k_r n/‖x‖²` (Cauchy–Schwarz). -/
theorem GroundCell.freqEnergy_integrable_pole {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖)
      (volume : Measure Phys) ∧
    Integrable (fun x : Phys => gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2)
      (volume : Measure Phys) ∧
    (∫ x : Phys, gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) ^ 2 ≤
      (E.gaussMass c r).toReal * ∫ x : Phys, gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2 := by
  obtain ⟨ρ, hρ, hchart⟩ := freqEnergy_chart Λ
  obtain ⟨b, hb⟩ := hchart l hl c
  obtain ⟨ψ, G', hG', hψs, hψ0, hψ1, hψin, hψout, hdG⟩ := freqEnergy_exists_bump hρ
  have iI := (E.freqEnergy_pole_core c b hρ hG' hr hψs hψ0 hψ1 hψin hψout hdG hb).1
  have iM := E.freqEnergy_integrable_mass c hr
  have hkn (x : Phys) : 0 ≤ gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) :=
    mul_nonneg (gaussKernel_pos r x).le (E.rellichDensity_nonneg _)
  have iJ : Integrable (fun x : Phys => gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖)
      (volume : Measure Phys) := by
    refine (iM.add iI).mono' (freqEnergy_aesm_pole E c r measurable_norm)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (hkn x) (norm_nonneg _))]
    have h := mul_le_mul_of_nonneg_left (freqEnergy_inv_le ‖x‖) (hkn x)
    simp only [Pi.add_apply, div_eq_mul_inv]
    linarith
  refine ⟨iJ, iI, ?_⟩
  have hm : (E.gaussMass c r).toReal = ∫ x : Phys, gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) := by
    rw [E.gaussMass_toReal_eq_integral c hr]
    simp only [freqEnergy_lift_eq]
  rw [hm]
  refine freqEnergy_cs_integral iM iJ iI fun t x => ?_
  have e : t * t * (gaussKernel r x *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))) +
      2 * t * (gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) +
      gaussKernel r x * E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) /
        ‖x‖ ^ 2 =
      (gaussKernel r x * E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))) *
        (t + ‖x‖⁻¹) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    ring
  rw [e]
  exact mul_nonneg (hkn x) (sq_nonneg _)

/-- `r⁻² exp(-κ/r²) ≤ (2/κ) exp(-(κ/2)/r²)`. -/
private theorem freqEnergy_inv_sq_mul_exp_le {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    1 / r ^ 2 * Real.exp (-κ / r ^ 2) ≤ 2 / κ * Real.exp (-(κ / 2) / r ^ 2) := by
  have hr2 : 0 < r ^ 2 := by positivity
  set u := κ / 2 / r ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hsplit : Real.exp (-κ / r ^ 2) = Real.exp (-u) * Real.exp (-(κ / 2) / r ^ 2) := by
    rw [← Real.exp_add]; congr 1; rw [hu]; field_simp; ring
  have h1 : u * Real.exp (-u) ≤ 1 := by
    have h := Real.add_one_le_exp u
    have hpos := Real.exp_pos (-u)
    calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) := by nlinarith
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 / r ^ 2 = 2 / κ * u := by rw [hu]; field_simp
  rw [hsplit, h2]
  have he := Real.exp_pos (-(κ / 2) / r ^ 2)
  have hk : 0 ≤ 2 / κ := by positivity
  calc 2 / κ * u * (Real.exp (-u) * Real.exp (-(κ / 2) / r ^ 2))
      = 2 / κ * (u * Real.exp (-u)) * Real.exp (-(κ / 2) / r ^ 2) := by ring
    _ ≤ 2 / κ * 1 * Real.exp (-(κ / 2) / r ^ 2) := by gcongr
    _ = 2 / κ * Real.exp (-(κ / 2) / r ^ 2) := by ring

/-! ## The count density of Prop N -/

/-- `1 ≤ (1 + N_U)²`. -/
private theorem freqEnergy_countWeight_ge (U : Set Cell) {n : ℕ} (q : Fin n → Cell × Fin 2) :
    1 ≤ (1 + taggedCount U q) ^ 2 := by
  have h0 : 0 ≤ taggedCount U q := by unfold taggedCount regionTagCount; exact Nat.cast_nonneg _
  nlinarith

/-- The count form of the column in terms of the column entries. -/
private theorem GroundCell.freqEnergy_countForm_column {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (U : Set Cell) (θ : Cell) :
    countForm U (E.column θ) = ∫ p, (1 + taggedCount U p.2.2) ^ 2 * ‖E.columnFun θ p‖ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
  unfold countForm GroundCell.column
  by_cases h : MemLp (E.columnFun θ) 2 (columnMeasure (Λ.supercell l hl) (spectators M l))
  · exact integral_congr_ae ((coeFn_curryL2 h).mono fun p hp => by simp only [hp])
  · have hae : AEStronglyMeasurable (E.columnFun θ)
        (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
      (E.columnFun_stronglyMeasurable.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have hni : ¬ Integrable (fun p : ColumnIndex (spectators M l) =>
        (1 + taggedCount U p.2.2) ^ 2 * ‖E.columnFun θ p‖ ^ 2)
        (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
      intro hi
      refine h ((memLp_two_iff_integrable_sq_norm hae).2
        (hi.mono' (hae.norm.pow 2) (ae_of_all _ fun p => ?_)))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := freqEnergy_countWeight_ge U p.2.2
      nlinarith [sq_nonneg ‖E.columnFun θ p‖]
    rw [curryL2_of_not_memLp h, integral_undef hni]
    have h0 : (fun p : ColumnIndex (spectators M l) => (1 + taggedCount U p.2.2) ^ 2 *
        ‖(0 : ColumnSpace (Λ.supercell l hl) (spectators M l)) p‖ ^ 2) =ᵐ[columnMeasure
          (Λ.supercell l hl) (spectators M l)] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (columnMeasure (Λ.supercell l hl) (spectators M l))]
        with p hp
      rw [hp, Pi.zero_apply, norm_zero]
      ring
    rw [integral_congr_ae h0, integral_zero]

/-- The count form of the column is measurable in the tag position. -/
private theorem GroundCell.freqEnergy_measurable_countForm {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) {U : Set Cell} (hU : MeasurableSet U) :
    Measurable fun θ : Cell => countForm U (E.column θ) := by
  have hF : StronglyMeasurable (Function.uncurry fun (θ : Cell) (p : ColumnIndex (spectators M l)) =>
      (1 + taggedCount U p.2.2) ^ 2 * ‖E.columnFun θ p‖ ^ 2) :=
    ((measurable_countWeight hU).comp measurable_snd).stronglyMeasurable.mul
      (E.columnFun_stronglyMeasurable.norm.pow 2)
  have e : (fun θ : Cell => countForm U (E.column θ)) = fun θ => ∫ p,
      (1 + taggedCount U p.2.2) ^ 2 * ‖E.columnFun θ p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) :=
    funext fun θ => E.freqEnergy_countForm_column U θ
  rw [e]
  exact hF.integral_prod_right.measurable

/-- `k_r C` is integrable, with `C = GroundCell.chartCount` the count density of Prop N:
`C ≤ (1 + spectators)² n`. -/
theorem GroundCell.freqEnergy_integrable_chartCount {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => gaussKernel r x * E.chartCount c a (c + x))
      (volume : Measure Phys) := by
  have hk : Continuous fun x : Phys => gaussKernel r x := by unfold gaussKernel; fun_prop
  have hmC : Measurable fun x : Phys => E.chartCount c a (c + x) :=
    (E.freqEnergy_measurable_countForm (measurableSet_radialCoreBall _ _ _)).comp
      ((PhysicalSpectator.measurable_greenProjection _).comp (measurable_const_add c))
  refine ((E.freqEnergy_integrable_mass c hr).const_mul ((1 + (spectators M l : ℝ)) ^ 2)).mono'
    (hk.measurable.mul hmC).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hC0 : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
  have hk0 := (gaussKernel_pos r x).le
  rw [Real.norm_of_nonneg (mul_nonneg hk0 hC0)]
  have hle : E.chartCount c a (c + x) ≤ (1 + (spectators M l : ℝ)) ^ 2 *
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) :=
    countForm_le (measurableSet_radialCoreBall _ _ _) _
  have := mul_le_mul_of_nonneg_left hle hk0
  linarith

/-! ## (5): the energy bound from Prop N -/

/-- **One ensemble.** Prop N in the form `-K C ≤ S + Z n/‖x‖` on
`B_R`, `R = a/24` (a.e. in the chart coordinate `x`), a cutoff `0 ≤ χ₀ ≤ 1` vanishing off
`B_1`, and the chart weight `ω = k_r χ₀(·/R)`, give
`E(r) ≤ M (N + 3/2)/(2r²) + 2 Z J + 2 K Q + 2 |∫ (k_r - ω) S|`,
`J = ∫ k_r n/‖x‖`, `Q = ∫_{B_R} k_r C`. -/
theorem GroundCell.freqEnergy_energy_le {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {a K r : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hr : 0 < r)
    {χ₀ : Phys → ℝ} (hχc : Continuous χ₀) (hχ0 : ∀ x, 0 ≤ χ₀ x) (hχ1 : ∀ x, χ₀ x ≤ 1)
    (hχout : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (hN : ∀ᵐ x : Phys, ‖x‖ < a / 24 → -K * E.chartCount c a (c + x) ≤
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        centreCharge M c / ‖x‖ * E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))) :
    E.gaussEnergy c r ≤
      (E.gaussMass c r).toReal * (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) /
          (2 * r ^ 2) +
        2 * centreCharge M c * (∫ x : Phys, gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) +
        2 * K * (∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x)) +
        2 * |∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))| := by
  have hR : 0 < a / 24 := by positivity
  have hwt0 : ∀ x, 0 ≤ gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) :=
    fun x => mul_nonneg (gaussKernel_pos r x).le (hχ0 _)
  have hwtk : ∀ x, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) ≤ gaussKernel r x :=
    fun x => mul_le_of_le_one_right (gaussKernel_pos r x).le (hχ1 _)
  have hwtout : ∀ x : Phys, a / 24 ≤ ‖x‖ → χ₀ ((a / 24)⁻¹ • x) = 0 := by
    intro x hx
    apply hχout
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div, le_div_iff₀ hR,
      one_mul]
    exact hx
  -- integrability
  have hkc : Continuous fun x : Phys => gaussKernel r x := by unfold gaussKernel; fun_prop
  have iS : Integrable (fun x : Phys => gaussKernel r x *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) (volume : Measure Phys) := by
    refine (integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one hkc
      (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul])
      E.integrable_rellichStress_μcell).congr (ae_of_all _ fun x => ?_)
    simp only [freqEnergy_lift_eq]
  have iwS : Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) (volume : Measure Phys) := by
    refine (integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one
      (φ := fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x))
      (hkc.mul (hχc.comp (continuous_const_smul _)))
      (fun x => by rw [abs_of_nonneg (hwt0 x), one_mul]; exact hwtk x)
      E.integrable_rellichStress_μcell).congr (ae_of_all _ fun x => ?_)
    simp only [freqEnergy_lift_eq]
  have iJ := (E.freqEnergy_integrable_pole c hr).1
  have hB : MeasurableSet (ball (0 : Phys) (a / 24)) := measurableSet_ball
  have iCB := (E.freqEnergy_integrable_chartCount c a hr).indicator hB
  -- Prop N against the chart weight
  have hpt : ∀ᵐ x : Phys, -K * (ball (0 : Phys) (a / 24)).indicator
      (fun x => gaussKernel r x * E.chartCount c a (c + x)) x -
      centreCharge M c * (gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) ≤
      gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) := by
    filter_upwards [hN] with x hx
    have hZ := centreCharge_nonneg M c
    have hn := E.rellichDensity_nonneg (greenProjection (Λ.supercell l hl) (c + x))
    have hC : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
    have hk := (gaussKernel_pos r x).le
    have hJ : 0 ≤ centreCharge M c * (gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) := by positivity
    by_cases hxB : ‖x‖ < a / 24
    · rw [Set.indicator_of_mem (by rwa [mem_ball_zero_iff])]
      have h2 := mul_le_mul_of_nonneg_left (hx hxB) (hwt0 x)
      rw [mul_add] at h2
      have h3 : gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * (centreCharge M c / ‖x‖ *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))) ≤
          centreCharge M c * (gaussKernel r x *
            E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) := by
        have e : centreCharge M c * (gaussKernel r x *
            E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) =
            gaussKernel r x * (centreCharge M c / ‖x‖ *
              E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (hwtk x) (by positivity)
      have h4 : -K * (gaussKernel r x * E.chartCount c a (c + x)) ≤
          gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * (-K * E.chartCount c a (c + x)) := by
        have := mul_le_mul_of_nonneg_left (hwtk x) (mul_nonneg hK hC)
        nlinarith
      linarith
    · rw [Set.indicator_of_notMem (by rwa [mem_ball_zero_iff]), hwtout x (not_lt.mp hxB)]
      simp only [mul_zero, zero_mul, zero_sub, neg_nonpos]
      exact hJ
  have iL : Integrable (fun x : Phys => -K * (ball (0 : Phys) (a / 24)).indicator
      (fun x => gaussKernel r x * E.chartCount c a (c + x)) x -
      centreCharge M c * (gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖))
      (volume : Measure Phys) := (iCB.const_mul (-K)).sub (iJ.const_mul _)
  have hint := integral_mono_ae iL iwS hpt
  rw [integral_sub (iCB.const_mul _) (iJ.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator hB] at hint
  -- the chart weight against the full Gaussian
  have hsplit : ∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) =
      (∫ x : Phys, gaussKernel r x *
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) -
      ∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) := by
    rw [← integral_sub iS iwS]
    congr 1
    funext x
    ring
  have hT := neg_abs_le (∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))
  have hid := (E.freqEnergy_identities c hr).2
  linarith

/-- **Uniform form.** The constant `D` is the one of Prop N
(`nuclear_form_lower`), fixed before the lattice and the scale `a`; the size threshold `L₀`
depends on the lattice and `a` only. For every larger size, ensemble, chart-separated centre,
cutoff profile `χ₀` and radius, with `ω = k_r χ₀(·/R)`, `R = a/24`:
`E(r) ≤ M (N + 3/2)/(2r²) + 2 Z J + 2 (D/a²) Q + 2 |∫ (k_r - ω) S|`,
and the same divided by `M > 0`. The last term is the stress tail, bounded by `frequency_derivative_lower` (2). -/
theorem freqEnergy_energy_upper :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ χ₀ : Phys → ℝ, Continuous χ₀ → (∀ x, 0 ≤ χ₀ x) →
      (∀ x, χ₀ x ≤ 1) → (∀ x, 1 ≤ ‖x‖ → χ₀ x = 0) → ∀ r : ℝ, 0 < r →
      E.gaussEnergy c r ≤
        (E.gaussMass c r).toReal * (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) /
            (2 * r ^ 2) +
          2 * centreCharge M c * (∫ x : Phys, gaussKernel r x *
            E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) +
          2 * (D / a ^ 2) *
            (∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x)) +
          2 * |∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))| ∧
      E.gaussEnergy c r / (E.gaussMass c r).toReal ≤
        (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) / (2 * r ^ 2) +
          (2 * centreCharge M c * (∫ x : Phys, gaussKernel r x *
            E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) +
          2 * (D / a ^ 2) *
            (∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x)) +
          2 * |∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))|) /
            (E.gaussMass c r).toReal := by
  obtain ⟨D, hD, hN⟩ := nuclear_form_lower
  refine ⟨D, hD, fun {Λ a} ha => ?_⟩
  obtain ⟨L₀, hL⟩ := hN ha
  refine ⟨L₀, fun l hl hle M E c hsep χ₀ hχc hχ0 hχ1 hχout r hr => ?_⟩
  have hNx : ∀ᵐ x : Phys, ‖x‖ < a / 24 → -(D / a ^ 2) * E.chartCount c a (c + x) ≤
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        centreCharge M c / ‖x‖ *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) := by
    filter_upwards [(measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
      (hL l hl hle E)] with x hx hxR
    have e : c + x - c = x := add_sub_cancel_left c x
    have h3 := (hx c hsep (by rw [e]; exact hxR)).2
    rw [e] at h3
    exact h3
  have h5 := E.freqEnergy_energy_le c ha (by positivity) hr hχc hχ0 hχ1 hχout hNx
  refine ⟨h5, ?_⟩
  have hm : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
  have e : (E.gaussMass c r).toReal * (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) /
      (2 * r ^ 2) = (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) / (2 * r ^ 2) *
      (E.gaussMass c r).toReal := by ring
  linarith

/-! ## (7): the pole moment -/

/-- `X² ≤ 2h + 8 Z r X + 4 r² w` gives `X ≤ √2 √h + 8 Z r + 2 r √w`. -/
private theorem freqEnergy_quad_le {X h Z r w : ℝ} (hh : 0 ≤ h) (hZ : 0 ≤ Z) (hr : 0 ≤ r)
    (hw : 0 ≤ w) (hX : X ^ 2 ≤ 2 * h + 8 * Z * r * X + 4 * r ^ 2 * w) :
    X ≤ Real.sqrt 2 * Real.sqrt h + 8 * Z * r + 2 * r * Real.sqrt w := by
  have hs : (Real.sqrt 2 * Real.sqrt h) ^ 2 = 2 * h := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hh]
  have hs0 : 0 ≤ Real.sqrt 2 * Real.sqrt h := by positivity
  have ht : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw
  have ht0 := Real.sqrt_nonneg w
  rw [← not_lt]
  intro hcon
  have hZr : 0 ≤ Z * r := mul_nonneg hZ hr
  have hu : 0 ≤ Real.sqrt 2 * Real.sqrt h + 2 * r * Real.sqrt w := by positivity
  have h1 : 0 < X - (Real.sqrt 2 * Real.sqrt h + 8 * Z * r + 2 * r * Real.sqrt w) := by linarith
  have h2 : 0 < X + (Real.sqrt 2 * Real.sqrt h + 8 * Z * r + 2 * r * Real.sqrt w) - 8 * Z * r := by
    linarith
  have h3 := mul_pos h1 h2
  have h4 : 0 ≤ r * (Real.sqrt 2 * Real.sqrt h) * Real.sqrt w := by positivity
  have h5 : 0 ≤ Z * r * (Real.sqrt 2 * Real.sqrt h + 2 * r * Real.sqrt w) := mul_nonneg hZr hu
  have h6 : r ^ 2 * Real.sqrt w ^ 2 = r ^ 2 * w := by rw [ht]
  nlinarith

/-- The algebra of (7): Cauchy–Schwarz `J² ≤ M P`, Hardy `P ≤ 4 (E + ε)` and (5)
`E ≤ M h/(2r²) + 2 Z J + 2 K Q + 2 T` give `r J/M ≤ √2 √h + 8 Z r + 2 r √((2KQ + 2T + ε)/M)`. -/
private theorem freqEnergy_moment_algebra {m J P En h Z K Q T ε r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hh : 0 ≤ h) (hZ : 0 ≤ Z) (hw : 0 ≤ 2 * K * Q + 2 * T + ε) (hCS : J ^ 2 ≤ m * P)
    (hH : P ≤ 4 * (En + ε)) (hE : En ≤ m * h / (2 * r ^ 2) + 2 * Z * J + 2 * K * Q + 2 * T) :
    r * J / m ≤ Real.sqrt 2 * Real.sqrt h + 8 * Z * r +
      2 * r * Real.sqrt ((2 * K * Q + 2 * T + ε) / m) := by
  have h1 : J ^ 2 ≤ 4 * m * (m * h / (2 * r ^ 2) + 2 * Z * J + 2 * K * Q + 2 * T + ε) := by
    have := mul_le_mul_of_nonneg_left hH hm.le
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 4 * m)
    nlinarith
  refine freqEnergy_quad_le hh hZ hr.le (div_nonneg hw hm.le) ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  have e : (2 * h + 8 * Z * r * (r * J / m) + 4 * r ^ 2 * ((2 * K * Q + 2 * T + ε) / m)) * m ^ 2 =
      r ^ 2 * (4 * m * (m * h / (2 * r ^ 2) + 2 * Z * J + 2 * K * Q + 2 * T + ε)) := by
    field_simp
    ring
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg r)

end ThermalCrystals.Ground
