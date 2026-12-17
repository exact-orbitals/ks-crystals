import ThermalCrystals.Ground.GaussianFrequencyDerivative

/-!
# Cauchy–Schwarz for the Gaussian frequency and the split of its derivative (CS)

For the actual tagged column `F = GroundCell.column`, lifted periodically to physical space, a
centre `c` and a radius `r > 0`, write `M(r)` for the Gaussian mass (`GroundCell.gaussMass`),
`N(r)` for its frequency (`frequency`), `μ_k(r)` for the Gaussian moments
(`GroundCell.gaussMoment`) and

  `R₂(r) = ∫ k_r(x) ‖x·∇F(c + x)‖² dx`   (`GroundCell.gaussRadialEnergy`),

where `x·∇F = ∑ₐ xₐ ∂ₐF` is built from the column gradient `GroundCell.columnGrad`.

Proved here:

* the integrand of `R₂` is integrable (`GroundCell.integrable_gaussRadialEnergy`); pointwise,
  `‖x·∇F‖² = ∑ₐ ∑_b xₐ x_b Re⟪∂ₐF, ∂_bF⟫` (`GroundCell.norm_sq_radial_columnGrad`);
* `N M = ∫ k_r Re⟪F, x·∇F⟫` (`GroundCell.frequency_mul_gaussMass_eq`). The current identity
  `∂ₐ n = 2 Re⟪F, ∂ₐF⟫` (`GroundCell.current_coeff`) and the first-order Gaussian Green identity
  (`integral_gaussGrad_lift`) in the directions `eₐ`, summed over `a`, give
  `∫ k_r Re⟪F, x·∇F⟫ = (r²/2) ∫ Δk_r n`, and `∫ Δk_r n = 2 M N / r²`;
* (CS) `(N M)² ≤ M R₂` (`frequency_cauchy_schwarz`), the Cauchy–Schwarz inequality with weight
  `k_r` for the two column-valued functions `F` and `x·∇F`;
* the algebraic split of the frequency derivative
  `r N' = 2 (M R₂ - (N M)²)/M² + (2 r²/M) 𝔉(r)` with
  `𝔉(r) = (9 M - 8 μ₂/r² + μ₄/r⁴)/(4 r²) - R₂/r²` (`GroundCell.frequency_derivative_split`), and
  with (CS) the lower bound `(2 r²/M) 𝔉(r) ≤ r N'` (`GroundCell.frequency_derivative_ge`).
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-! ## Two general inequalities -/

/-- Cauchy–Schwarz over the three coordinates: `‖∑ₐ xₐ Gₐ‖² ≤ |x|² ∑ₐ ‖Gₐ‖²`. -/
private theorem norm_sq_coord_sum_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (x : Phys) (G : Fin 3 → H) :
    ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • G a‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑ a : Fin 3, ‖G a‖ ^ 2 := by
  have h1 : ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • G a‖ ≤ ∑ a : Fin 3, |x a| * ‖G a‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • G a‖ ^ 2
      ≤ (∑ a : Fin 3, |x a| * ‖G a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ a : Fin 3, |x a| ^ 2) * ∑ a : Fin 3, ‖G a‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Fin 3 => |x a|) fun a => ‖G a‖
    _ = ‖x‖ ^ 2 * ∑ a : Fin 3, ‖G a‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [sq_abs]

/-- The square of a real combination of three vectors, expanded:
`‖∑ₐ xₐ Gₐ‖² = ∑ₐ ∑_b xₐ x_b Re⟪Gₐ, G_b⟫`. -/
private theorem norm_sq_coord_sum_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : Phys) (G : Fin 3 → H) :
    ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • G a‖ ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, x a * x b * (inner ℂ (G a) (G b)).re := by
  have h : (inner ℂ (∑ a : Fin 3, ((x a : ℝ) : ℂ) • G a)
      (∑ b : Fin 3, ((x b : ℝ) : ℂ) • G b)).re = ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • G a‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]

/-- Weighted Cauchy–Schwarz for two Hilbert-space valued functions:
`(∫ w Re⟪F, G⟫)² ≤ (∫ w ‖F‖²) (∫ w ‖G‖²)` for a nonnegative weight `w`. -/
private theorem sq_integral_mul_re_inner_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    {F G : α → H} (hF : Integrable (fun x => w x * ‖F x‖ ^ 2) μ)
    (hG : Integrable (fun x => w x * ‖G x‖ ^ 2) μ)
    (hFG : Integrable (fun x => w x * (inner ℂ (F x) (G x)).re) μ) :
    (∫ x, w x * (inner ℂ (F x) (G x)).re ∂μ) ^ 2 ≤
      (∫ x, w x * ‖F x‖ ^ 2 ∂μ) * ∫ x, w x * ‖G x‖ ^ 2 ∂μ := by
  have hpt : ∀ (t : ℝ) (x : α), w x * ‖(t : ℂ) • F x + G x‖ ^ 2 =
      t * t * (w x * ‖F x‖ ^ 2) + 2 * t * (w x * (inner ℂ (F x) (G x)).re) +
        w x * ‖G x‖ ^ 2 := by
    intro t x
    rw [@norm_add_sq ℂ, norm_smul, inner_smul_left, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    ring
  have key : ∀ t : ℝ, 0 ≤ (∫ x, w x * ‖F x‖ ^ 2 ∂μ) * (t * t) +
      2 * (∫ x, w x * (inner ℂ (F x) (G x)).re ∂μ) * t + ∫ x, w x * ‖G x‖ ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, w x * ‖(t : ℂ) • F x + G x‖ ^ 2 ∂μ :=
      integral_nonneg fun x => mul_nonneg (hw x) (sq_nonneg _)
    have h12 : Integrable (fun x => t * t * (w x * ‖F x‖ ^ 2) +
        2 * t * (w x * (inner ℂ (F x) (G x)).re)) μ :=
      (hF.const_mul _).add (hFG.const_mul _)
    rw [integral_congr_ae (ae_of_all _ (hpt t)), integral_add h12 hG,
      integral_add (hF.const_mul _) (hFG.const_mul _), integral_const_mul,
      integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

/-- A strongly measurable cell function has a strongly measurable shifted periodic lift. -/
private theorem stronglyMeasurable_lift_shift {β : Type*} [TopologicalSpace β] (L : Lattice)
    (c : Phys) {f : Cell → β} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x : Phys => L.lift f (c + x)) :=
  hf.comp_measurable ((measurable_liftId L).comp (measurable_const.add measurable_id))

/-! ## The radial energy -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- `R₂(r) = ∫ k_r ‖x·∇F‖²` about the centre `c`. -/
def GroundCell.gaussRadialEnergy (E : GroundCell M l hl) (c : Phys) (r : ℝ) : ℝ :=
  ∫ x : Phys, gaussKernel r x *
    ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2

end Cell

namespace GroundCell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The lifted radial derivative `x ↦ x·∇F(c + x)` is strongly measurable. -/
theorem stronglyMeasurable_radial_columnGrad (E : GroundCell M l hl) (c : Phys) :
    StronglyMeasurable (fun x : Phys => ∑ a : Fin 3,
      ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun a _ => ?_
  have hx : Continuous fun x : Phys => ((x a : ℝ) : ℂ) := by fun_prop
  exact hx.stronglyMeasurable.smul
    (stronglyMeasurable_lift_shift _ c (E.columnGrad_stronglyMeasurable a))

/-- The radial energy density in tensor form: `‖x·∇F‖² = ∑ₐ ∑_b xₐ x_b τ_ab` with the stress
tensor `τ_ab = Re⟪∂ₐF, ∂_bF⟫`, at the lifted point `c + x`. -/
theorem norm_sq_radial_columnGrad (E : GroundCell M l hl) (c x : Phys) :
    ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, x a * x b * (Λ.supercell l hl).lift
        (fun y => (inner ℂ (E.columnGrad a y) (E.columnGrad b y)).re) (c + x) :=
  norm_sq_coord_sum_eq x fun a => (Λ.supercell l hl).lift (E.columnGrad a) (c + x)

/-- Pointwise bound of the radial energy density: `k_r ‖x·∇F‖² ≤ |x|² k_r T`, with `T` the tag
kinetic density. -/
theorem gaussKernel_mul_radial_sq_le (E : GroundCell M l hl) (c : Phys) (r : ℝ) (x : Phys) :
    gaussKernel r x *
        ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2 ≤
      ‖x‖ ^ 2 * gaussKernel r x * (Λ.supercell l hl).lift E.rellichKinetic (c + x) := by
  have h := norm_sq_coord_sum_le x fun a => (Λ.supercell l hl).lift (E.columnGrad a) (c + x)
  calc gaussKernel r x *
        ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2
      ≤ gaussKernel r x * (‖x‖ ^ 2 *
          ∑ a : Fin 3, ‖(Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (gaussKernel_pos r x).le
    _ = ‖x‖ ^ 2 * gaussKernel r x * (Λ.supercell l hl).lift E.rellichKinetic (c + x) := by
        simp only [Lattice.lift, rellichKinetic]
        ring

/-- The second Gaussian moment of the tag kinetic density is finite: `|x|² k_r T` is
integrable. -/
theorem integrable_sq_gauss_mul_rellichKinetic (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) :
    Integrable (fun x : Phys => ‖x‖ ^ 2 * gaussKernel r x *
      (Λ.supercell l hl).lift E.rellichKinetic (c + x)) volume :=
  integrable_gauss_mul_lift (Λ.supercell l hl) c (show 0 < 4 * r by linarith)
    (by positivity : (0 : ℝ) ≤ 1 + 8 * r ^ 2) (φ := fun x => ‖x‖ ^ 2 * gaussKernel r x)
    (by unfold gaussKernel; fun_prop)
    (fun x => by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_pos r x).le)]
      have h := one_add_sq_mul_gaussKernel_le hr x
      nlinarith [gaussKernel_pos r x])
    E.integrable_rellichKinetic_μcell

/-- The integrand `k_r ‖x·∇F‖²` of the radial energy is integrable. -/
theorem integrable_gaussRadialEnergy (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => gaussKernel r x *
      ‖∑ a : Fin 3, ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x)‖ ^ 2)
      volume := by
  refine (E.integrable_sq_gauss_mul_rellichKinetic c hr).mono' ?_ (ae_of_all _ fun x => ?_)
  · have hk : Continuous fun x : Phys => gaussKernel r x := by unfold gaussKernel; fun_prop
    exact (hk.stronglyMeasurable.mul
      ((E.stronglyMeasurable_radial_columnGrad c).norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (gaussKernel_pos r x).le (sq_nonneg _))]
    exact E.gaussKernel_mul_radial_sq_le c r x

/-! ## The identity `N M = ∫ k_r Re⟪F, x·∇F⟫` -/

private theorem integrable_gaussGrad_current (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) (a : Fin 3) :
    Integrable (fun x : Phys => gaussGrad (physBasis a) r x *
      (Λ.supercell l hl).lift (E.rellichCurrent a) (c + x)) volume :=
  integrable_gauss_mul_lift (Λ.supercell l hl) c (show 0 < 4 * r by linarith)
    (by positivity : 0 ≤ ‖physBasis a‖ * (1 + 8 * r ^ 2) / r ^ 2)
    (φ := gaussGrad (physBasis a) r) (by unfold gaussGrad gaussKernel; fun_prop)
    (fun x => by
      have := norm_gaussGrad_le 0 (physBasis a) hr x
      rwa [sub_zero, Complex.norm_real, Real.norm_eq_abs] at this)
    (E.integrable_rellichCurrent_μcell a)

private theorem integrable_gaussHess_density (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) (a : Fin 3) :
    Integrable (fun x : Phys => gaussHess (physBasis a) r x *
      (Λ.supercell l hl).lift E.rellichDensity (c + x)) volume :=
  integrable_gauss_mul_lift (Λ.supercell l hl) c (show 0 < 4 * r by linarith)
    (by positivity : 0 ≤ ‖physBasis a‖ ^ 2 * (1 / r ^ 4 + 1 / r ^ 2) * (1 + 8 * r ^ 2))
    (φ := gaussHess (physBasis a) r) (by unfold gaussHess gaussKernel; fun_prop)
    (fun x => by
      have := norm_gaussHess_le 0 (physBasis a) hr x
      rwa [sub_zero, Complex.norm_real, Real.norm_eq_abs] at this)
    (E.rellich_isLaplacian).1

/-- One integration by parts against the Gaussian in the direction `eₐ`:
`∫ ∂ₐk_r jₐ = -∫ ∂ₐ²k_r n`, from the current identity `∂ₐ n = jₐ`. -/
private theorem integral_gaussGrad_current (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) (a : Fin 3) :
    ∫ x : Phys, gaussGrad (physBasis a) r x *
        (Λ.supercell l hl).lift (E.rellichCurrent a) (c + x) =
      -∫ x : Phys, gaussHess (physBasis a) r x *
        (Λ.supercell l hl).lift E.rellichDensity (c + x) :=
  integral_gaussGrad_lift (Λ.supercell l hl) (E.rellich_isLaplacian).1
    (E.integrable_rellichCurrent_μcell a) (physBasis a)
    (fun n => by
      rw [E.current_coeff a n, inner_physBasis]
      rfl) c hr

/-- The three second derivatives of the Gaussian add up to its Laplacian. -/
private theorem sum_integral_gaussHess_density (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) :
    ∑ a : Fin 3, ∫ x : Phys, gaussHess (physBasis a) r x *
        (Λ.supercell l hl).lift E.rellichDensity (c + x) =
      ∫ x : Phys, gaussLap r x * (Λ.supercell l hl).lift E.rellichDensity (c + x) := by
  rw [← integral_finsetSum _ fun a _ => E.integrable_gaussHess_density c hr a]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussHess, gaussLap, inner_physBasis, norm_physBasis]
  rw [EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-- Pointwise, `k_r Re⟪F, x·∇F⟫ = -(r²/2) ∑ₐ ∂ₐk_r jₐ` with `jₐ = 2 Re⟪F, ∂ₐF⟫`. -/
private theorem gauss_mul_re_inner_radial (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) (x : Phys) :
    gaussKernel r x * (inner ℂ ((Λ.supercell l hl).lift E.column (c + x))
        (∑ a : Fin 3, ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x))).re =
      -(r ^ 2 / 2) * ∑ a : Fin 3, gaussGrad (physBasis a) r x *
        (Λ.supercell l hl).lift (E.rellichCurrent a) (c + x) := by
  have hr0 : r ≠ 0 := hr.ne'
  simp only [inner_sum, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul, gaussGrad,
    inner_physBasis, Lattice.lift, rellichCurrent]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  field_simp

/-- The integrand `k_r Re⟪F, x·∇F⟫` of `GroundCell.frequency_mul_gaussMass_eq` is integrable. -/
theorem integrable_gauss_re_inner_radial (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) :
    Integrable (fun x : Phys => gaussKernel r x *
      (inner ℂ ((Λ.supercell l hl).lift E.column (c + x))
        (∑ a : Fin 3, ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x))).re)
      volume :=
  ((integrable_finsetSum _ fun a _ => E.integrable_gaussGrad_current c hr a).const_mul
    (-(r ^ 2 / 2))).congr (ae_of_all _ fun x => (E.gauss_mul_re_inner_radial c hr x).symm)

/-- **Radial form of `N M`.** For the actual tagged column `F`, any physical centre `c` and
radius `r > 0`, `N(r) M(r) = ∫ k_r(x) Re⟪F(c + x), x·∇F(c + x)⟫ dx`, where
`x·∇F = ∑ₐ xₐ ∂ₐF`. -/
theorem frequency_mul_gaussMass_eq (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    frequency (fun s => (E.gaussMass c s).toReal) r * (E.gaussMass c r).toReal =
      ∫ x : Phys, gaussKernel r x *
        (inner ℂ ((Λ.supercell l hl).lift E.column (c + x))
          (∑ a : Fin 3, ((x a : ℝ) : ℂ) •
            (Λ.supercell l hl).lift (E.columnGrad a) (c + x))).re := by
  have hD : HasDerivAt (fun s => (E.gaussMass c s).toReal)
      (∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
        (Λ.supercell l hl).lift E.rellichDensity (c + x)) r :=
    E.hasDerivAt_gaussMass c hr
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  rw [frequency_eq hD hpos hr,
    integral_congr_ae (ae_of_all _ fun x => E.gauss_mul_re_inner_radial c hr x),
    integral_const_mul, integral_finsetSum _ fun a _ => E.integrable_gaussGrad_current c hr a]
  simp only [E.integral_gaussGrad_current c hr]
  rw [Finset.sum_neg_distrib, E.sum_integral_gaussHess_density c hr,
    E.integral_gaussLap_density c hr, ← E.gaussMass_toReal_eq_integral c hr]
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : (E.gaussMass c r).toReal ≠ 0 := hpos.ne'
  field_simp

/-- Moment form of `N M`: `N(r) M(r) = μ₂(r)/(2 r²) - (3/2) M(r)`
(`GroundCell.frequency_gaussMass_eq` multiplied by `M`). -/
theorem frequency_mul_gaussMass_eq_moment (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) :
    frequency (fun s => (E.gaussMass c s).toReal) r * (E.gaussMass c r).toReal =
      E.gaussMoment c 2 r / (2 * r ^ 2) - 3 / 2 * (E.gaussMass c r).toReal := by
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  rw [E.frequency_gaussMass_eq c hr]
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : (E.gaussMass c r).toReal ≠ 0 := hpos.ne'
  field_simp

end GroundCell

/-! ## (CS) and the split of the frequency derivative -/

/-- **(CS).** `(N M)² ≤ M R₂`: the Cauchy–Schwarz inequality with weight `k_r` for the
lifted column `F` and its radial derivative `x·∇F`, applied to `N M = ∫ k_r Re⟪F, x·∇F⟫`. -/
theorem frequency_cauchy_schwarz {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (r : ℝ) (hr : 0 < r) :
    (frequency (fun s => (E.gaussMass c s).toReal) r * (E.gaussMass c r).toReal) ^ 2 ≤
      (E.gaussMass c r).toReal * E.gaussRadialEnergy c r := by
  have hn : ∀ x : Phys, gaussKernel r x * (Λ.supercell l hl).lift E.rellichDensity (c + x) =
      gaussKernel r x * ‖(Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 := fun x => by
    simp only [Lattice.lift, GroundCell.rellichDensity]
  have hM : (E.gaussMass c r).toReal =
      ∫ x : Phys, gaussKernel r x * ‖(Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 :=
    (E.gaussMass_toReal_eq_integral c hr).trans (integral_congr_ae (ae_of_all _ hn))
  have hF : Integrable (fun x : Phys => gaussKernel r x *
      ‖(Λ.supercell l hl).lift E.column (c + x)‖ ^ 2) volume :=
    (integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one (φ := gaussKernel r)
      (by unfold gaussKernel; fun_prop)
      (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul])
      (E.rellich_isLaplacian).1).congr (ae_of_all _ hn)
  have h := sq_integral_mul_re_inner_le (μ := volume) (w := gaussKernel r)
    (F := fun x : Phys => (Λ.supercell l hl).lift E.column (c + x))
    (G := fun x : Phys => ∑ a : Fin 3,
      ((x a : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad a) (c + x))
    (fun x => (gaussKernel_pos r x).le) hF (E.integrable_gaussRadialEnergy c hr)
    (E.integrable_gauss_re_inner_radial c hr)
  rw [E.frequency_mul_gaussMass_eq c hr, hM]
  exact h

/-- Algebraic core of `frequency_derivative_lower`, from the proved (PM) (`GroundCell.pure_moment_identity`):
`r N' = 2 (M R₂ - N² M²)/M² + (2 r²/M) 𝔉(r)` with
`𝔉(r) = (9 M - 8 μ₂/r² + μ₄/r⁴)/(4 r²) - R₂/r²`, the moment form of
`¼ ∫ (|x|²/r² - 1) k_r Δn - R₂/r²`. -/
theorem GroundCell.frequency_derivative_split {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r D : ℝ} (hr : 0 < r)
    (hD : HasDerivAt (frequency fun s => (E.gaussMass c s).toReal) D r) :
    r * D = 2 * ((E.gaussMass c r).toReal * E.gaussRadialEnergy c r -
          (frequency (fun s => (E.gaussMass c s).toReal) r * (E.gaussMass c r).toReal) ^ 2) /
          (E.gaussMass c r).toReal ^ 2 +
        2 * r ^ 2 / (E.gaussMass c r).toReal *
          ((9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
            + E.gaussMoment c 4 r / r ^ 4) / (4 * r ^ 2) - E.gaussRadialEnergy c r / r ^ 2) := by
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  rw [E.pure_moment_identity c hr hD]
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : (E.gaussMass c r).toReal ≠ 0 := hpos.ne'
  field_simp
  ring

/-- The split of the frequency derivative with (CS) applied: `(2 r²/M) 𝔉(r) ≤ r N'`, with
`𝔉(r) = (9 M - 8 μ₂/r² + μ₄/r⁴)/(4 r²) - R₂/r²`. -/
theorem GroundCell.frequency_derivative_ge {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r D : ℝ} (hr : 0 < r)
    (hD : HasDerivAt (frequency fun s => (E.gaussMass c s).toReal) D r) :
    2 * r ^ 2 / (E.gaussMass c r).toReal *
        ((9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
          + E.gaussMoment c 4 r / r ^ 4) / (4 * r ^ 2) - E.gaussRadialEnergy c r / r ^ 2) ≤
      r * D := by
  have hcs := frequency_cauchy_schwarz E c r hr
  have h0 : 0 ≤ 2 * ((E.gaussMass c r).toReal * E.gaussRadialEnergy c r -
      (frequency (fun s => (E.gaussMass c s).toReal) r * (E.gaussMass c r).toReal) ^ 2) /
      (E.gaussMass c r).toReal ^ 2 :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hcs)) (sq_nonneg _)
  rw [E.frequency_derivative_split c hr hD]
  linarith

end ThermalCrystals.Ground
