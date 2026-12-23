module

public import ThermalCrystals.Ground.FrequencyCauchySchwarz
public import ThermalCrystals.Ground.GaussianTailBounds

/-!
# The Gaussian moments of the kinetic density and the stress

With `M` the Gaussian mass, `μ_k` the Gaussian moments of the density, `T` the kinetic density of
the held electron, `S` the stress density and `k_r` the Gaussian of width `r`,

  `∫ (|x|²/r² - 1) k_r(x) (T/2 + S)(c + x) dx = (9 M - 8 μ₂/r² + μ₄/r⁴)/(4 r²)`.

This is the derivative in `s` at `s = r` of the Gaussian Rellich identity `∫ k_s (T + 2S) = μ₂/(2
s⁴) - 3 M/(2 s²)`, because `(|x|²/r² - 1) k_r = r ∂_r k_r - k_r`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace ThermalCrystals.Ground

/-- **Differentiation in the radius** of the Gaussian average of an integrable periodic function:
`d/ds ∫ k_s(x) j(c + x) dx = ∫ (|x|²/r³) k_r(x) j(c + x) dx` at `s = r > 0`, and the integrand
of the derivative is integrable. -/
theorem hasDerivAt_gauss_lift (L : Lattice) (c : Phys) {j : Cell → ℝ}
    (hj : Integrable j μcell) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x * L.lift j (c + x)) ∧
      HasDerivAt (fun s => ∫ x : Phys, gaussKernel s x * L.lift j (c + x))
        (∫ x : Phys, ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x * L.lift j (c + x)) r := by
  have h4r : 0 < 4 * r := by linarith
  have hint : ∀ s, 0 < s → Integrable (fun x : Phys => gaussKernel s x * L.lift j (c + x)) :=
    fun s hs => integrable_gauss_mul_lift L c hs zero_le_one (by unfold gaussKernel; fun_prop)
      (fun x => by rw [abs_of_pos (gaussKernel_pos s x), one_mul]) hj
  have hF' : Integrable (fun x : Phys => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x * L.lift j (c + x)) :=
    integrable_gauss_mul_lift L c h4r (by positivity : (0 : ℝ) ≤ 8 / r)
      (φ := fun x => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) (by unfold gaussKernel; fun_prop)
      (fun x => by
        have := norm_gaussKernel_deriv_le hr
          (show r ∈ Ioo (r / 2) (2 * r) from ⟨by linarith, by linarith⟩) x
        rwa [Real.norm_eq_abs] at this) hj
  have hbi : Integrable (fun x : Phys =>
      8 / r * (gaussKernel (4 * r) x * L.lift (fun θ => |j θ|) (c + x))) :=
    (integrable_gauss_mul_lift L c h4r zero_le_one (φ := gaussKernel (4 * r))
      (by unfold gaussKernel; fun_prop)
      (fun x => by rw [abs_of_pos (gaussKernel_pos _ x), one_mul]) hj.abs).const_mul _
  have hbound : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      ‖‖x‖ ^ 2 / s ^ 3 * gaussKernel s x * L.lift j (c + x)‖ ≤
        8 / r * (gaussKernel (4 * r) x * L.lift (fun θ => |j θ|) (c + x)) := by
    refine ae_of_all _ fun x s hs => ?_
    rw [norm_mul]
    have h1 := norm_gaussKernel_deriv_le hr hs x
    have h2 : ‖L.lift j (c + x)‖ = L.lift (fun θ => |j θ|) (c + x) := by
      simp only [Lattice.lift, Real.norm_eq_abs]
    rw [h2]
    have h3 : 0 ≤ L.lift (fun θ => |j θ|) (c + x) := by
      simp only [Lattice.lift]
      exact abs_nonneg _
    calc ‖‖x‖ ^ 2 / s ^ 3 * gaussKernel s x‖ * L.lift (fun θ => |j θ|) (c + x)
        ≤ 8 / r * gaussKernel (4 * r) x * L.lift (fun θ => |j θ|) (c + x) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ = _ := by ring
  have hmeas : ∀ᶠ s in 𝓝 r,
      AEStronglyMeasurable (fun x : Phys => gaussKernel s x * L.lift j (c + x)) volume := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact (hint s hs).aestronglyMeasurable
  have hdiff : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      HasDerivAt (fun t => gaussKernel t x * L.lift j (c + x))
        (‖x‖ ^ 2 / s ^ 3 * gaussKernel s x * L.lift j (c + x)) s :=
    ae_of_all _ fun x s hs => (hasDerivAt_gaussKernel x (by linarith [hs.1])).mul_const _
  refine ⟨hF', ?_⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (x : Phys) => gaussKernel t x * L.lift j (c + x))
    (F' := fun (t : ℝ) (x : Phys) => ‖x‖ ^ 2 / t ^ 3 * gaussKernel t x * L.lift j (c + x))
    (Ioo_mem_nhds (show r / 2 < r by linarith) (show r < 2 * r by linarith)) hmeas (hint r hr)
    hF'.aestronglyMeasurable hbound hbi hdiff).2

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The cell function `T + 2S` is integrable. -/
private theorem integrable_kineticStress (E : GroundCell M l hl) :
    Integrable (fun y => E.rellichKinetic y + 2 * E.rellichStress y) μcell :=
  (E.rellich_isLaplacian.2.1.const_mul (1 / 2)).congr (ae_of_all _ fun y => by ring)

/-- The Gaussian Rellich identity in moment form, at every radius `s > 0`:
`∫ k_s (T + 2S) = μ₂/(2 s⁴) - 3 M/(2 s²)`. -/
theorem gauss_rellich_moment (E : GroundCell M l hl) (c : Phys) {s : ℝ} (hs : 0 < s) :
    ∫ x : Phys, gaussKernel s x *
        (Λ.supercell l hl).lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x) =
      E.gaussMoment c 2 s / (2 * s ^ 4) - 3 * (E.gaussMass c s).toReal / (2 * s ^ 2) := by
  rw [E.gauss_rellich c hs, mul_comm (E.gaussMass c s).toReal,
    E.frequency_mul_gaussMass_eq_moment c hs]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp

/-- The function `(|x|²/r² - 1) k_r (T/2 + S)` is integrable and `∫ (|x|²/r² - 1) k_r(x) (T/2 +
S)(c + x) dx = (9 M - 8 μ₂/r² + μ₄/r⁴)/(4 r²)`. -/
theorem gauss_second_moment (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Phys => (‖x‖ ^ 2 / r ^ 2 - 1) * gaussKernel r x *
        (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))) ∧
      ∫ x : Phys, (‖x‖ ^ 2 / r ^ 2 - 1) * gaussKernel r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) =
        (9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
          + E.gaussMoment c 4 r / r ^ 4) / (4 * r ^ 2) := by
  have hj := E.integrable_kineticStress
  obtain ⟨hF', hG⟩ := hasDerivAt_gauss_lift (Λ.supercell l hl) c hj hr
  have hk : Integrable (fun x : Phys => gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x)) :=
    integrable_gauss_mul_lift _ c hr zero_le_one (by unfold gaussKernel; fun_prop)
      (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul]) hj
  -- the right side as a function of the radius, and its derivative
  have hpos (s : ℝ) (hs : 0 < s) : 0 < (E.gaussMass c s).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c s).ne' (E.gaussMass_lt_top c hs).ne
  have hM := E.hasDerivAt_gaussMass c hr
  rw [E.gaussMoment_two_div_eq c] at hM
  have hA := E.hasDerivAt_gaussMoment_two c hr
  have hr0 : r ≠ 0 := hr.ne'
  have hK := (hA.div ((hasDerivAt_id' r).const_mul 2) (by positivity)).sub
    ((hM.const_mul 3).div ((hasDerivAt_pow 2 r).const_mul 2) (by positivity))
  have hev : (fun s => ∫ x : Phys, gaussKernel s x *
      (Λ.supercell l hl).lift (fun y => E.rellichKinetic y + 2 * E.rellichStress y) (c + x)) =ᶠ[𝓝 r]
      fun s => E.gaussMoment c 2 s / s ^ 3 / (2 * s) -
        3 * (E.gaussMass c s).toReal / (2 * s ^ 2) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [E.gauss_rellich_moment c hs]
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
  have hu := (hG.congr_of_eventuallyEq hev.symm).unique hK
  have hG0 := E.gauss_rellich_moment c hr
  simp only [lift_eq_greenProjection] at hF' hk hu hG0
  -- `(u - 1) k_r (T/2 + S) = ½ (r (|x|²/r³) k_r (T + 2S) - k_r (T + 2S))`
  have hpt : ∀ x : Phys, (‖x‖ ^ 2 / r ^ 2 - 1) * gaussKernel r x *
      (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) =
      1 / 2 * (r * (‖x‖ ^ 2 / r ^ 3 * gaussKernel r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) +
            2 * E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))))) -
        1 / 2 * (gaussKernel r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) +
            2 * E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))) := by
    intro x
    field_simp
  have hI : Integrable (fun x : Phys => 1 / 2 * (r * (‖x‖ ^ 2 / r ^ 3 * gaussKernel r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) +
            2 * E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))))) -
        1 / 2 * (gaussKernel r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) +
            2 * E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))))) :=
    ((hF'.const_mul r).const_mul _).sub (hk.const_mul _)
  refine ⟨hI.congr (ae_of_all _ fun x => (hpt x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_sub ((hF'.const_mul r).const_mul _)
    (hk.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, hu, hG0]
  have hm0 : (E.gaussMass c r).toReal ≠ 0 := (hpos r hr).ne'
  field_simp
  ring

end GroundCell

end ThermalCrystals.Ground
