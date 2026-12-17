import ThermalCrystals.Ground.ColumnGaussRellich

/-!
# Second Gaussian moment and the derivative of the Gaussian frequency (PM)

For the actual tagged column `F = GroundCell.column` with density `n = ‖F‖²` lifted
periodically to physical space, a centre `c` and a radius `r > 0`, write

  `μ_k(r) = ∫ |x|^k k_r(x) n(c + x) dx`   (`GroundCell.gaussMoment`),

`M(r) = μ_0(r)` for the Gaussian mass (`GroundCell.gaussMass`) and
`N(r) = (r/2) ∂_r log(M(r)/r³)` for its frequency (`frequency`).

Proved here, with no equation of motion used:

* `M'(r) = μ₂(r)/r³` (`GroundCell.gaussMoment_two_div_eq`, restating the derivative of
  `GroundCell.hasDerivAt_gaussMass`);
* `d/dr [μ₂(r)/r³] = μ₄(r)/r⁶ - 3 μ₂(r)/r⁴` (`GroundCell.hasDerivAt_gaussMoment_two`), by
  differentiation under the integral sign;
* `N(r) = μ₂(r)/(2 r² M(r)) - 3/2` (`GroundCell.frequency_gaussMass_eq`);
* `N` is differentiable at every `r > 0`, with
  `r N'(r) = -μ₂/(r² M) + μ₄/(2 r⁴ M) - μ₂²/(2 r⁴ M²)`
  (`GroundCell.hasDerivAt_frequency_gaussMass`);
* the pure moment identity `r N' = -2 N² + (9 M - 8 μ₂/r² + μ₄/r⁴)/(2 M)`
  (`GroundCell.pure_moment_identity`).
-/

noncomputable section

open MeasureTheory Set Filter

namespace ThermalCrystals.Ground

/-- `u² e^{-u} ≤ 4` for `u ≥ 0`. -/
private theorem sq_mul_exp_neg_le_four {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 4 := by
  have h1 : u / 2 * Real.exp (-(u / 2)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one (u / 2)).trans (Real.exp_le_one_iff.2 (by norm_num))
  have h0 : 0 ≤ u / 2 * Real.exp (-(u / 2)) := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hsq : (u / 2 * Real.exp (-(u / 2))) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have hexp : Real.exp (-u) = Real.exp (-(u / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hid : u ^ 2 * Real.exp (-u) = 4 * (u / 2 * Real.exp (-(u / 2))) ^ 2 := by
    rw [hexp]
    ring
  rw [hid]
  linarith

/-- The fourth-moment weight is dominated by a wider Gaussian, uniformly for the radius in
`(r/2, 2r)`. -/
private theorem gaussKernel_fourth_le {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (r / 2) (2 * r))
    (x : Phys) :
    ‖x‖ ^ 4 / s ^ 6 * gaussKernel s x ≤ (256 / r ^ 2) * gaussKernel (4 * r) x := by
  have hs0 : 0 < s := by linarith [hs.1]
  let q := ‖x‖ ^ 2
  let u := q / (4 * s ^ 2)
  have hu0 : 0 ≤ u := by positivity
  have hu : u ^ 2 * Real.exp (-u) ≤ 4 := sq_mul_exp_neg_le_four hu0
  have hid : ‖x‖ ^ 4 / s ^ 6 * gaussKernel s x =
      (16 / s ^ 2) * (u ^ 2 * Real.exp (-u)) * Real.exp (-q / (4 * s ^ 2)) := by
    rw [gaussKernel]
    change ‖x‖ ^ 4 / s ^ 6 * Real.exp (-q / (2 * s ^ 2)) = _
    have hexp : Real.exp (-q / (2 * s ^ 2)) =
        Real.exp (-u) * Real.exp (-q / (4 * s ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [u]
      ring
    rw [hexp]
    dsimp [u, q]
    field_simp [hs0.ne']
    ring
  have htail : Real.exp (-q / (4 * s ^ 2)) ≤ gaussKernel (4 * r) x := by
    rw [gaussKernel]
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have hsq : s ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hs0.le hs.2.le 2
    nlinarith
  have hc : 16 / s ^ 2 ≤ 64 / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (r / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs.1.le 2
    nlinarith
  rw [hid]
  calc
    (16 / s ^ 2) * (u ^ 2 * Real.exp (-u)) * Real.exp (-q / (4 * s ^ 2)) ≤
        (64 / r ^ 2) * 4 * gaussKernel (4 * r) x := by gcongr
    _ = (256 / r ^ 2) * gaussKernel (4 * r) x := by ring

/-- The radial derivative of `(|x|²/s³) k_s(x)` is dominated by a wider Gaussian, uniformly for
the radius in `(r/2, 2r)`. -/
private theorem abs_gaussMomentDeriv_le {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (r / 2) (2 * r))
    (x : Phys) :
    |(‖x‖ ^ 4 / s ^ 6 - 3 * ‖x‖ ^ 2 / s ^ 4) * gaussKernel s x| ≤
      (304 / r ^ 2) * gaussKernel (4 * r) x := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hk : 0 ≤ gaussKernel (4 * r) x / r ^ 2 :=
    div_nonneg (gaussKernel_pos _ _).le (by positivity)
  have h40 : 0 ≤ ‖x‖ ^ 4 / s ^ 6 * gaussKernel s x :=
    mul_nonneg (by positivity) (gaussKernel_pos _ _).le
  have h20 : 0 ≤ ‖x‖ ^ 2 / s ^ 3 * gaussKernel s x :=
    mul_nonneg (by positivity) (gaussKernel_pos _ _).le
  have h4 : ‖x‖ ^ 4 / s ^ 6 * gaussKernel s x ≤ 256 * (gaussKernel (4 * r) x / r ^ 2) := by
    have h := gaussKernel_fourth_le hr hs x
    have he : (256 / r ^ 2) * gaussKernel (4 * r) x = 256 * (gaussKernel (4 * r) x / r ^ 2) := by
      ring
    rwa [he] at h
  have h2 : ‖x‖ ^ 2 / s ^ 3 * gaussKernel s x ≤ (8 / r) * gaussKernel (4 * r) x := by
    have h := norm_gaussKernel_deriv_le hr hs x
    rwa [Real.norm_eq_abs, abs_of_nonneg h20] at h
  have h3s : 3 / s ≤ 6 / r := by
    rw [div_le_div_iff₀ hs0 hr]
    linarith [hs.1]
  have h2' : (3 / s) * (‖x‖ ^ 2 / s ^ 3 * gaussKernel s x) ≤
      48 * (gaussKernel (4 * r) x / r ^ 2) := by
    calc
      (3 / s) * (‖x‖ ^ 2 / s ^ 3 * gaussKernel s x) ≤
          (6 / r) * ((8 / r) * gaussKernel (4 * r) x) := by gcongr
      _ = 48 * (gaussKernel (4 * r) x / r ^ 2) := by ring
  have h2'0 : 0 ≤ (3 / s) * (‖x‖ ^ 2 / s ^ 3 * gaussKernel s x) :=
    mul_nonneg (by positivity) h20
  have hsplit : (‖x‖ ^ 4 / s ^ 6 - 3 * ‖x‖ ^ 2 / s ^ 4) * gaussKernel s x =
      ‖x‖ ^ 4 / s ^ 6 * gaussKernel s x - (3 / s) * (‖x‖ ^ 2 / s ^ 3 * gaussKernel s x) := by
    ring
  have he : (304 / r ^ 2) * gaussKernel (4 * r) x = 304 * (gaussKernel (4 * r) x / r ^ 2) := by
    ring
  rw [hsplit, he, abs_le]
  constructor <;> linarith

/-- The radial derivative of the weight `(|x|²/s³) k_s(x)` of the mass derivative. -/
private theorem hasDerivAt_sq_div_cube_mul_gaussKernel (x : Phys) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => ‖x‖ ^ 2 / t ^ 3 * gaussKernel t x)
      ((‖x‖ ^ 4 / s ^ 6 - 3 * ‖x‖ ^ 2 / s ^ 4) * gaussKernel s x) s := by
  have h1 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 / t ^ 3) (-(3 * ‖x‖ ^ 2) / s ^ 4) s := by
    convert (hasDerivAt_const s (‖x‖ ^ 2)).div (hasDerivAt_pow 3 s) (pow_ne_zero 3 hs.ne') using 1
    field_simp [hs.ne']
    ring
  convert h1.mul (hasDerivAt_gaussKernel x hs) using 1
  field_simp [hs.ne']
  ring

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The `k`-th Gaussian moment `μ_k(r) = ∫ |x|^k k_r(x) n(c + x) dx` of the tagged column
density `n = ‖F‖²` about the physical centre `c`, on the periodic lift of the supercell. -/
def gaussMoment (E : GroundCell M l hl) (c : Phys) (k : ℕ) (r : ℝ) : ℝ :=
  ∫ x : Phys, ‖x‖ ^ k * gaussKernel r x *
    (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)

/-- The lifted column density seen from the centre `c`. -/
private def shiftedDensity (E : GroundCell M l hl) (c : Phys) (x : Phys) : ℝ :=
  (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)

private theorem shiftedDensity_nonneg (E : GroundCell M l hl) (c : Phys) (x : Phys) :
    0 ≤ shiftedDensity E c x := by
  simp only [shiftedDensity, Lattice.lift]
  positivity

private theorem gaussMoment_eq (E : GroundCell M l hl) (c : Phys) (k : ℕ) (r : ℝ) :
    E.gaussMoment c k r = ∫ x : Phys, ‖x‖ ^ k * gaussKernel r x * shiftedDensity E c x := rfl

/-- A continuous Gaussian-dominated weight is integrable against the shifted column density. -/
private theorem integrable_mul_shiftedDensity (E : GroundCell M l hl) (c : Phys) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {φ : Phys → ℝ} (hφ : Continuous φ)
    (hb : ∀ x, |φ x| ≤ B * gaussKernel R x) :
    Integrable (fun x => φ x * shiftedDensity E c x) volume :=
  integrable_gauss_mul_lift (Λ.supercell l hl) c hR hB hφ hb E.rellich_isLaplacian.1

private theorem integrable_gaussKernel_mul (E : GroundCell M l hl) (c : Phys) {s : ℝ}
    (hs : 0 < s) : Integrable (fun x : Phys => gaussKernel s x * shiftedDensity E c x) volume :=
  integrable_mul_shiftedDensity E c hs zero_le_one (φ := gaussKernel s)
    (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos s x), one_mul])

private theorem integrable_sq_div_cube (E : GroundCell M l hl) (c : Phys) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Phys => ‖x‖ ^ 2 / s ^ 3 * gaussKernel s x * shiftedDensity E c x)
      volume :=
  integrable_mul_shiftedDensity E c (show 0 < 4 * s by linarith) (by positivity : 0 ≤ 8 / s)
    (φ := fun x => ‖x‖ ^ 2 / s ^ 3 * gaussKernel s x) (by unfold gaussKernel; fun_prop)
    (fun x => by
      have h := norm_gaussKernel_deriv_le hs
        (show s ∈ Ioo (s / 2) (2 * s) from ⟨by linarith, by linarith⟩) x
      rwa [Real.norm_eq_abs] at h)

private theorem integrable_fourth_div (E : GroundCell M l hl) (c : Phys) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Phys => ‖x‖ ^ 4 / s ^ 6 * gaussKernel s x * shiftedDensity E c x)
      volume :=
  integrable_mul_shiftedDensity E c (show 0 < 4 * s by linarith)
    (by positivity : 0 ≤ 256 / s ^ 2)
    (φ := fun x => ‖x‖ ^ 4 / s ^ 6 * gaussKernel s x) (by unfold gaussKernel; fun_prop)
    (fun x => by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (gaussKernel_pos _ _).le)]
      exact gaussKernel_fourth_le hs ⟨by linarith, by linarith⟩ x)

private theorem integrable_gaussMomentDeriv (E : GroundCell M l hl) (c : Phys) {s : ℝ}
    (hs : 0 < s) :
    Integrable (fun x : Phys => (‖x‖ ^ 4 / s ^ 6 - 3 * ‖x‖ ^ 2 / s ^ 4) * gaussKernel s x *
      shiftedDensity E c x) volume :=
  integrable_mul_shiftedDensity E c (show 0 < 4 * s by linarith)
    (by positivity : 0 ≤ 304 / s ^ 2)
    (φ := fun x => (‖x‖ ^ 4 / s ^ 6 - 3 * ‖x‖ ^ 2 / s ^ 4) * gaussKernel s x)
    (by unfold gaussKernel; fun_prop)
    (fun x => abs_gaussMomentDeriv_le hs ⟨by linarith, by linarith⟩ x)

/-- The second moment integrand is integrable. -/
private theorem integrable_gaussMoment_two (E : GroundCell M l hl) (c : Phys) {s : ℝ}
    (hs : 0 < s) :
    Integrable (fun x : Phys => ‖x‖ ^ 2 * gaussKernel s x * shiftedDensity E c x) volume := by
  refine ((integrable_sq_div_cube E c hs).const_mul (s ^ 3)).congr (ae_of_all _ fun x => ?_)
  have hs0 : s ≠ 0 := hs.ne'
  simp only
  field_simp

/-- The fourth moment integrand is integrable. -/
private theorem integrable_gaussMoment_four (E : GroundCell M l hl) (c : Phys) {s : ℝ}
    (hs : 0 < s) :
    Integrable (fun x : Phys => ‖x‖ ^ 4 * gaussKernel s x * shiftedDensity E c x) volume := by
  refine ((integrable_fourth_div E c hs).const_mul (s ^ 6)).congr (ae_of_all _ fun x => ?_)
  have hs0 : s ≠ 0 := hs.ne'
  simp only
  field_simp

/-- `∫ (|x|²/s³) k_s n = μ₂(s)/s³`, for every real `s`. -/
private theorem integral_sq_div_cube (E : GroundCell M l hl) (c : Phys) (s : ℝ) :
    ∫ x : Phys, ‖x‖ ^ 2 / s ^ 3 * gaussKernel s x * shiftedDensity E c x =
      E.gaussMoment c 2 s / s ^ 3 := by
  rw [gaussMoment_eq, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

/-- The derivative of the Gaussian mass (`hasDerivAt_gaussMass`) is `μ₂(r)/r³`. The identity
is linearity of the integral and does not use the positivity of `r`; the hypothesis is kept so
that the statement has the same shape as its neighbours. -/
theorem gaussMoment_two_div_eq (E : GroundCell M l hl) (c : Phys) {r : ℝ} (_hr : 0 < r) :
    (∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)) = E.gaussMoment c 2 r / r ^ 3 :=
  integral_sq_div_cube E c r

/-- Differentiation of `μ₂(s)/s³` under the integral sign:
`d/dr [μ₂(r)/r³] = μ₄(r)/r⁶ - 3 μ₂(r)/r⁴`. -/
theorem hasDerivAt_gaussMoment_two (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => E.gaussMoment c 2 s / s ^ 3)
      (E.gaussMoment c 4 r / r ^ 6 - 3 * E.gaussMoment c 2 r / r ^ 4) r := by
  have hbound : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      ‖(‖x‖ ^ 4 / s ^ 6 - 3 * ‖x‖ ^ 2 / s ^ 4) * gaussKernel s x * shiftedDensity E c x‖ ≤
        (304 / r ^ 2) * (gaussKernel (4 * r) x * shiftedDensity E c x) := by
    refine ae_of_all _ fun x s hs => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (shiftedDensity_nonneg E c x)]
    calc
      _ ≤ ((304 / r ^ 2) * gaussKernel (4 * r) x) * shiftedDensity E c x :=
        mul_le_mul_of_nonneg_right (abs_gaussMomentDeriv_le hr hs x)
          (shiftedDensity_nonneg E c x)
      _ = _ := by ring
  have hdiff : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      HasDerivAt (fun t => ‖x‖ ^ 2 / t ^ 3 * gaussKernel t x * shiftedDensity E c x)
        ((‖x‖ ^ 4 / s ^ 6 - 3 * ‖x‖ ^ 2 / s ^ 4) * gaussKernel s x * shiftedDensity E c x) s := by
    refine ae_of_all _ fun x s hs => ?_
    exact (hasDerivAt_sq_div_cube_mul_gaussKernel x (by linarith [hs.1])).mul_const _
  have hmeas : ∀ᶠ s in nhds r, AEStronglyMeasurable
      (fun x : Phys => ‖x‖ ^ 2 / s ^ 3 * gaussKernel s x * shiftedDensity E c x) volume := by
    filter_upwards [Ioo_mem_nhds (show r / 2 < r by linarith) (show r < 2 * r by linarith)]
      with s hs
    exact (integrable_sq_div_cube E c (by linarith [hs.1])).aestronglyMeasurable
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (x : Phys) => ‖x‖ ^ 2 / t ^ 3 * gaussKernel t x * shiftedDensity E c x)
    (F' := fun (t : ℝ) (x : Phys) => (‖x‖ ^ 4 / t ^ 6 - 3 * ‖x‖ ^ 2 / t ^ 4) * gaussKernel t x *
      shiftedDensity E c x)
    (x₀ := r) (s := Ioo (r / 2) (2 * r))
    (bound := fun x : Phys => (304 / r ^ 2) * (gaussKernel (4 * r) x * shiftedDensity E c x))
    (Ioo_mem_nhds (by linarith) (by linarith)) hmeas (integrable_sq_div_cube E c hr)
    (integrable_gaussMomentDeriv E c hr).aestronglyMeasurable hbound
    ((integrable_gaussKernel_mul E c (show 0 < 4 * r by linarith)).const_mul _) hdiff).2
  have hval : ∫ x : Phys, (‖x‖ ^ 4 / r ^ 6 - 3 * ‖x‖ ^ 2 / r ^ 4) * gaussKernel r x *
      shiftedDensity E c x =
      E.gaussMoment c 4 r / r ^ 6 - 3 * E.gaussMoment c 2 r / r ^ 4 := by
    have i4 := integrable_gaussMoment_four E c hr
    have i2 := integrable_gaussMoment_two E c hr
    calc
      ∫ x : Phys, (‖x‖ ^ 4 / r ^ 6 - 3 * ‖x‖ ^ 2 / r ^ 4) * gaussKernel r x *
          shiftedDensity E c x
          = ∫ x : Phys, ((r ^ 6)⁻¹ * (‖x‖ ^ 4 * gaussKernel r x * shiftedDensity E c x) -
              3 / r ^ 4 * (‖x‖ ^ 2 * gaussKernel r x * shiftedDensity E c x)) := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            simp only
            ring
      _ = (r ^ 6)⁻¹ * E.gaussMoment c 4 r - 3 / r ^ 4 * E.gaussMoment c 2 r := by
            rw [integral_sub (i4.const_mul _) (i2.const_mul _), integral_const_mul,
              integral_const_mul, gaussMoment_eq, gaussMoment_eq]
      _ = _ := by ring
  rw [hval] at hD
  have hfun : (fun s => ∫ x : Phys, ‖x‖ ^ 2 / s ^ 3 * gaussKernel s x * shiftedDensity E c x) =
      fun s => E.gaussMoment c 2 s / s ^ 3 := funext fun s => integral_sq_div_cube E c s
  rwa [hfun] at hD

/-- The Gaussian frequency in terms of the second moment: `N = μ₂/(2 r² M) - 3/2`. -/
theorem frequency_gaussMass_eq (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    frequency (fun s => (E.gaussMass c s).toReal) r =
      E.gaussMoment c 2 r / (2 * r ^ 2 * (E.gaussMass c r).toReal) - 3 / 2 := by
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  have hD := E.hasDerivAt_gaussMass c hr
  rw [E.gaussMoment_two_div_eq c hr] at hD
  rw [frequency_eq hD hpos hr]
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : (E.gaussMass c r).toReal ≠ 0 := hpos.ne'
  field_simp

/-- The Gaussian frequency is differentiable at every positive radius, with
`r N' = -μ₂/(r² M) + μ₄/(2 r⁴ M) - μ₂²/(2 r⁴ M²)`. -/
theorem hasDerivAt_frequency_gaussMass (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    ∃ D, HasDerivAt (frequency fun s => (E.gaussMass c s).toReal) D r ∧
      r * D = -(E.gaussMoment c 2 r) / (r ^ 2 * (E.gaussMass c r).toReal)
        + E.gaussMoment c 4 r / (2 * r ^ 4 * (E.gaussMass c r).toReal)
        - (E.gaussMoment c 2 r) ^ 2 / (2 * r ^ 4 * (E.gaussMass c r).toReal ^ 2) := by
  have hpos (s : ℝ) (hs : 0 < s) : 0 < (E.gaussMass c s).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c s).ne' (E.gaussMass_lt_top c hs).ne
  have hM := E.hasDerivAt_gaussMass c hr
  rw [E.gaussMoment_two_div_eq c hr] at hM
  have hA := E.hasDerivAt_gaussMoment_two c hr
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : (E.gaussMass c r).toReal ≠ 0 := (hpos r hr).ne'
  have hG : HasDerivAt
      (fun s => E.gaussMoment c 2 s / s ^ 3 * s / (2 * (E.gaussMass c s).toReal) - 3 / 2)
      ((((E.gaussMoment c 4 r / r ^ 6 - 3 * E.gaussMoment c 2 r / r ^ 4) * r +
            E.gaussMoment c 2 r / r ^ 3 * 1) * (2 * (E.gaussMass c r).toReal) -
          E.gaussMoment c 2 r / r ^ 3 * r * (2 * (E.gaussMoment c 2 r / r ^ 3))) /
        (2 * (E.gaussMass c r).toReal) ^ 2) r :=
    ((hA.mul (hasDerivAt_id' r)).div (hM.const_mul 2) (mul_pos two_pos (hpos r hr)).ne').sub_const
      (3 / 2)
  refine ⟨_, hG.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [lt_mem_nhds hr] with s hs
    rw [E.frequency_gaussMass_eq c hs]
    have hs0 : s ≠ 0 := hs.ne'
    have hms0 : (E.gaussMass c s).toReal ≠ 0 := (hpos s hs).ne'
    field_simp
  · field_simp
    ring

/-- **Pure moment identity** (PM):
`r N' = -2 N² + (9 M - 8 μ₂/r² + μ₄/r⁴)/(2 M)`. -/
theorem pure_moment_identity (E : GroundCell M l hl) (c : Phys) {r D : ℝ} (hr : 0 < r)
    (hD : HasDerivAt (frequency fun s => (E.gaussMass c s).toReal) D r) :
    r * D = -2 * (frequency (fun s => (E.gaussMass c s).toReal) r) ^ 2 +
      (9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
        + E.gaussMoment c 4 r / r ^ 4) / (2 * (E.gaussMass c r).toReal) := by
  obtain ⟨D', hD', hrD'⟩ := E.hasDerivAt_frequency_gaussMass c hr
  have hpos : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : (E.gaussMass c r).toReal ≠ 0 := hpos.ne'
  rw [hD.unique hD', hrD', E.frequency_gaussMass_eq c hr]
  field_simp
  ring

end GroundCell

end ThermalCrystals.Ground
