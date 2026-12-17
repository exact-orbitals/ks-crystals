import ThermalCrystals.Ground.ColumnRellich
import ThermalCrystals.Ground.GaussianGreenGrad

/-!
# The Gaussian Rellich identity of the tagged column

For the actual tagged column `F = GroundCell.column`, with
`n = ‖F‖²`, `T = ∑ₐ ‖∂ₐF‖²`, `S = Re⟪F, (K_spec + V_x - E₀) F⟫`, the Gaussian mass
`M(r) = ∫ k_r(x) n(c + x) dx` and the frequency `N(r) = (r/2) ∂_r log(M(r)/r³)`,

  `∫ k_r(x) (T + 2S)(c + x) dx = M(r) N(r) / r²`.

Proof: the periodic Rellich identity `Δn = 2T + 4S` (`GroundCell.rellich_isLaplacian`, from
`column_graph`) is transferred to physical space by the Gaussian Green identity
(`IsLaplacian.integral_gauss`), giving `2 ∫ k_r (T + 2S) = ∫ Δk_r n`; and
`Δk_r = (1/r)(|x|²/r³) k_r - (3/r²) k_r` with `∫ (|x|²/r³) k_r n = M'(r)`
(`hasDerivAt_gaussMass`), so `∫ Δk_r n = M'/r - 3M/r² = 2 M N / r²` (`frequency_eq`).
-/

noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Ground

/-- Integrability of a Gaussian-dominated continuous weight against the shifted periodic lift
of an integrable cell function. -/
theorem integrable_gauss_mul_lift (L : Lattice) (c : Phys) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    {φ : Phys → ℝ} (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ B * gaussKernel R x) {h : Cell → ℝ}
    (hh : Integrable h μcell) :
    Integrable (fun x => φ x * L.lift h (c + x)) volume := by
  have hf : AEStronglyMeasurable (fun y : Phys => (φ (y - c) : ℂ)) volume :=
    (continuous_ofReal.comp (hφ.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hi := integrable_gauss_lift L c hR hB hf
    (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb (y - c)) hh.ofReal
  refine (hi.re.comp_add_left c).congr (ae_of_all _ fun x => ?_)
  simp only [add_sub_cancel_left, Lattice.lift]
  rw [RCLike.re_to_complex, Complex.re_ofReal_mul]
  rfl

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The real Gaussian mass is the Gaussian integral of the lifted column density. -/
theorem gaussMass_toReal_eq_integral (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    (E.gaussMass c r).toReal =
      ∫ x : Phys, gaussKernel r x * (Λ.supercell l hl).lift E.rellichDensity (c + x) := by
  have hρ := (E.rellich_isLaplacian).1
  have hint := integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) hρ
  have hnn : 0 ≤ᵐ[volume] fun x : Phys =>
      gaussKernel r x * (Λ.supercell l hl).lift E.rellichDensity (c + x) :=
    ae_of_all _ fun x => mul_nonneg (gaussKernel_pos r x).le (sq_nonneg _)
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  have hof' : ENNReal.ofReal (∫ x : Phys, gaussKernel r x *
      (Λ.supercell l hl).lift E.rellichDensity (c + x)) = E.gaussMass c r := by
    rw [hof, gaussMass]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (gaussKernel_pos r x).le]
    congr 1
    simp only [Lattice.lift, rellichDensity]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hof', ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- **Gaussian Rellich identity**.
For the actual tagged column of a ground cell, any physical centre `c` and radius `r > 0`,
`∫ k_r(x) (T + 2S)(c + x) dx = M(r) N(r) / r²`, where `T` is the tag kinetic density,
`S` the stress density, `M` the Gaussian mass and `N` its frequency. -/
theorem gauss_rellich (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    ∫ x : Phys, gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x) =
      (E.gaussMass c r).toReal * frequency (fun s => (E.gaussMass c s).toReal) r / r ^ 2 := by
  set S := Λ.supercell l hl
  have hΔ := E.rellich_isLaplacian
  have hρ := hΔ.1
  -- the mass, its derivative and the frequency
  have hD : HasDerivAt (fun s => (E.gaussMass c s).toReal)
      (∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x)) r :=
    E.hasDerivAt_gaussMass c hr
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  rw [frequency_eq hD hpos hr, E.gaussMass_toReal_eq_integral c hr]
  rw [E.gaussMass_toReal_eq_integral c hr] at hpos
  set m := ∫ x : Phys, gaussKernel r x * S.lift E.rellichDensity (c + x)
  set m' := ∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x)
  -- Green: `2 ∫ k_r (T + 2S) = ∫ Δk_r n`
  have hG := IsLaplacian.integral_gauss S hΔ c hr
  have hL : ∫ x : Phys, gaussKernel r x *
      S.lift (fun y => 2 * E.rellichKinetic y + 4 * E.rellichStress y) (c + x) =
      2 * ∫ x : Phys, gaussKernel r x *
        S.lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Lattice.lift]
    ring
  -- `Δk_r = (1/r) (|x|²/r³) k_r - (3/r²) k_r`
  have i1 := integrable_gauss_mul_lift S c (show 0 < 4 * r by linarith) (by positivity : 0 ≤ 8 / r)
    (φ := fun x => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) (by unfold gaussKernel; fun_prop)
    (fun x => by
      have := norm_gaussKernel_deriv_le hr
        (show r ∈ Set.Ioo (r / 2) (2 * r) from ⟨by linarith, by linarith⟩) x
      rwa [Real.norm_eq_abs] at this) hρ
  have i2 := integrable_gauss_mul_lift S c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) hρ
  have hR : ∫ x : Phys, gaussLap r x * S.lift E.rellichDensity (c + x) = (1 / r) * m' - 3 / r ^ 2 * m := by
    calc ∫ x : Phys, gaussLap r x * S.lift E.rellichDensity (c + x)
        = ∫ x : Phys, ((1 / r) * ((‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x)) -
            3 / r ^ 2 * (gaussKernel r x * S.lift E.rellichDensity (c + x))) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [gaussLap]
          field_simp
      _ = _ := by
          rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  rw [hL, hR] at hG
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : m ≠ 0 := hpos.ne'
  have : ∫ x : Phys, gaussKernel r x *
        S.lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x) =
      ((1 / r) * m' - 3 / r ^ 2 * m) / 2 := by linarith
  rw [this]
  field_simp

/-- `∫ Δk_r(x) n(c + x) dx = M'(r)/r - 3M(r)/r²`, with `M' = ∫ (|x|²/r³) k_r n`. -/
theorem integral_gaussLap_density (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    ∫ x : Phys, gaussLap r x * (Λ.supercell l hl).lift E.rellichDensity (c + x) =
      (1 / r) * (∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
          (Λ.supercell l hl).lift E.rellichDensity (c + x)) -
        3 / r ^ 2 * ∫ x : Phys, gaussKernel r x * (Λ.supercell l hl).lift E.rellichDensity (c + x) := by
  set S := Λ.supercell l hl
  have hρ := (E.rellich_isLaplacian).1
  have i1 := integrable_gauss_mul_lift S c (show 0 < 4 * r by linarith) (by positivity : 0 ≤ 8 / r)
    (φ := fun x => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) (by unfold gaussKernel; fun_prop)
    (fun x => by
      have := norm_gaussKernel_deriv_le hr
        (show r ∈ Set.Ioo (r / 2) (2 * r) from ⟨by linarith, by linarith⟩) x
      rwa [Real.norm_eq_abs] at this) hρ
  have i2 := integrable_gauss_mul_lift S c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) hρ
  have hr0 : r ≠ 0 := hr.ne'
  calc ∫ x : Phys, gaussLap r x * S.lift E.rellichDensity (c + x)
      = ∫ x : Phys, ((1 / r) * ((‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x)) -
          3 / r ^ 2 * (gaussKernel r x * S.lift E.rellichDensity (c + x))) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [gaussLap]
        field_simp
    _ = _ := by
        rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]

/-- The unit coordinate vector `eₐ` of physical space. -/
def physBasis (a : Fin 3) : Phys := EuclideanSpace.single a (1 : ℝ)

theorem inner_physBasis (a : Fin 3) (x : Phys) : ⟪physBasis a, x⟫_ℝ = x a := by
  simp [physBasis, EuclideanSpace.inner_single_left]

theorem norm_physBasis (a : Fin 3) : ‖physBasis a‖ = 1 := by
  simp [physBasis, EuclideanSpace.single, PiLp.norm_single]

/-- The Gaussian energy `E(r) = ∫ ‖∇ₓ (k_r^{1/2} F)(c + x)‖² dx`, with the
gradient of the lifted column given by the lifted column gradient `columnGrad`:
`∂ₐ(k_r^{1/2} F) = k_r^{1/2} ∂ₐF - (xₐ/(2r²)) k_r^{1/2} F`. -/
def gaussEnergy (E : GroundCell M l hl) (c : Phys) (r : ℝ) : ℝ :=
  ∫ x : Phys, ∑ a : Fin 3,
    ‖((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x) -
      ((x a / (2 * r ^ 2) * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) •
        (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2

private theorem norm_ofReal_smul_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α β : ℝ) (u w : H) :
    ‖(α : ℂ) • u - (β : ℂ) • w‖ ^ 2 =
      α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖w‖ ^ 2 - α * β * (2 * (inner ℂ w u).re) := by
  rw [@norm_sub_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    Complex.conj_ofReal]
  have h : (inner ℂ u w).re = (inner ℂ w u).re := by rw [← inner_conj_symm, Complex.conj_re]
  simp only [RCLike.re_to_complex, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, h]
  ring

/-- **Gaussian energy identity**.
`E(r) = ∫ k_r T + (3/4 - N/2) M / r²` for the actual tagged column. -/
theorem gaussEnergy_eq (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    E.gaussEnergy c r =
      (∫ x : Phys, gaussKernel r x * (Λ.supercell l hl).lift E.rellichKinetic (c + x)) +
        (3 / 4 - frequency (fun s => (E.gaussMass c s).toReal) r / 2) *
          (E.gaussMass c r).toReal / r ^ 2 := by
  set S := Λ.supercell l hl
  have hρ := (E.rellich_isLaplacian).1
  have hD : HasDerivAt (fun s => (E.gaussMass c s).toReal)
      (∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x)) r :=
    E.hasDerivAt_gaussMass c hr
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  rw [frequency_eq hD hpos hr, E.gaussMass_toReal_eq_integral c hr]
  rw [E.gaussMass_toReal_eq_integral c hr] at hpos
  have hLap := E.integral_gaussLap_density c hr
  set m := ∫ x : Phys, gaussKernel r x * S.lift E.rellichDensity (c + x)
  set m' := ∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x)
  -- integrability of the pieces
  have iT := integrable_gauss_mul_lift S c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) E.integrable_rellichKinetic_μcell
  have i1 := integrable_gauss_mul_lift S c (show 0 < 4 * r by linarith) (by positivity : 0 ≤ 8 / r)
    (φ := fun x => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) (by unfold gaussKernel; fun_prop)
    (fun x => by
      have := norm_gaussKernel_deriv_le hr
        (show r ∈ Set.Ioo (r / 2) (2 * r) from ⟨by linarith, by linarith⟩) x
      rwa [Real.norm_eq_abs] at this) hρ
  have iG (a : Fin 3) := integrable_gauss_mul_lift S c (show 0 < 4 * r by linarith)
    (by positivity : 0 ≤ ‖physBasis a‖ * (1 + 8 * r ^ 2) / r ^ 2)
    (φ := gaussGrad (physBasis a) r) (by unfold gaussGrad gaussKernel; fun_prop)
    (fun x => by
      have := norm_gaussGrad_le 0 (physBasis a) hr x
      rwa [sub_zero, Complex.norm_real, Real.norm_eq_abs] at this)
    (E.integrable_rellichCurrent_μcell a)
  have iH (a : Fin 3) := integrable_gauss_mul_lift S c (show 0 < 4 * r by linarith)
    (by positivity : 0 ≤ ‖physBasis a‖ ^ 2 * (1 / r ^ 4 + 1 / r ^ 2) * (1 + 8 * r ^ 2))
    (φ := gaussHess (physBasis a) r) (by unfold gaussHess gaussKernel; fun_prop)
    (fun x => by
      have := norm_gaussHess_le 0 (physBasis a) hr x
      rwa [sub_zero, Complex.norm_real, Real.norm_eq_abs] at this) hρ
  -- the pointwise expansion of the energy density
  have hpt : ∀ x : Phys, (∑ a : Fin 3,
      ‖((Real.sqrt (gaussKernel r x) : ℝ) : ℂ) • S.lift (E.columnGrad a) (c + x) -
        ((x a / (2 * r ^ 2) * Real.sqrt (gaussKernel r x) : ℝ) : ℂ) •
          S.lift E.column (c + x)‖ ^ 2) =
      gaussKernel r x * S.lift E.rellichKinetic (c + x) +
        (1 / (4 * r)) * ((‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x)) +
        (1 / 2) * ∑ a : Fin 3, gaussGrad (physBasis a) r x * S.lift (E.rellichCurrent a) (c + x) := by
    intro x
    have hk := (gaussKernel_pos r x).le
    have hs : Real.sqrt (gaussKernel r x) ^ 2 = gaussKernel r x := Real.sq_sqrt hk
    simp only [norm_ofReal_smul_sub_sq, Lattice.lift, rellichKinetic, rellichDensity,
      rellichCurrent, gaussGrad, inner_physBasis]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, mul_pow, hs, ← inner_conj_symm (E.column _) (E.columnGrad _ _),
      Complex.conj_re]
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    simp only [hs]
    ring
  -- assemble
  have hcur (a : Fin 3) := integral_gaussGrad_lift S hρ (E.integrable_rellichCurrent_μcell a)
    (physBasis a) (fun n => by
      rw [E.current_coeff a n, inner_physBasis]
      rfl) c hr
  have hHsum : ∑ a : Fin 3, ∫ x : Phys, gaussHess (physBasis a) r x * S.lift E.rellichDensity (c + x) =
      ∫ x : Phys, gaussLap r x * S.lift E.rellichDensity (c + x) := by
    rw [← integral_finsetSum _ fun a _ => iH a]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussHess, gaussLap, inner_physBasis, norm_physBasis]
    rw [EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  have i12 : Integrable (fun x : Phys => gaussKernel r x * S.lift E.rellichKinetic (c + x) +
      (1 / (4 * r)) * ((‖x‖ ^ 2 / r ^ 3) * gaussKernel r x * S.lift E.rellichDensity (c + x))) :=
    iT.add (i1.const_mul _)
  have i3 : Integrable (fun x : Phys => (1 / 2 : ℝ) * ∑ a : Fin 3,
      gaussGrad (physBasis a) r x * S.lift (E.rellichCurrent a) (c + x)) :=
    (integrable_finsetSum _ fun a _ => iG a).const_mul _
  rw [gaussEnergy, integral_congr_ae (ae_of_all _ hpt), integral_add i12 i3,
    integral_add iT (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun a _ => iG a]
  simp only [hcur]
  rw [Finset.sum_neg_distrib, hHsum, hLap]
  have hm'def : (∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
      S.lift E.rellichDensity (c + x)) = m' := rfl
  rw [hm'def]
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : m ≠ 0 := hpos.ne'
  field_simp
  ring

/-- **Gaussian energy identity, stress form**.
`E(r) = M (N/2 + 3/4) / r² - 2 ∫ k_r S`. -/
theorem gaussEnergy_eq_stress (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    E.gaussEnergy c r =
      (E.gaussMass c r).toReal *
          (frequency (fun s => (E.gaussMass c s).toReal) r / 2 + 3 / 4) / r ^ 2 -
        2 * ∫ x : Phys, gaussKernel r x * (Λ.supercell l hl).lift E.rellichStress (c + x) := by
  set S := Λ.supercell l hl
  have iT := integrable_gauss_mul_lift S c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) E.integrable_rellichKinetic_μcell
  have iS := integrable_gauss_mul_lift S c hr zero_le_one
    (φ := gaussKernel r) (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) E.integrable_rellichStress_μcell
  have hR := E.gauss_rellich c hr
  have hsplit : ∫ x : Phys, gaussKernel r x *
      S.lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x) =
      (∫ x : Phys, gaussKernel r x * S.lift E.rellichKinetic (c + x)) +
        2 * ∫ x : Phys, gaussKernel r x * S.lift E.rellichStress (c + x) := by
    rw [← integral_const_mul, ← integral_add iT (iS.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Lattice.lift]
    ring
  rw [hsplit] at hR
  rw [E.gaussEnergy_eq c hr]
  linear_combination hR

end GroundCell

end ThermalCrystals.Ground
