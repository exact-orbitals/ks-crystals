module

public import ThermalCrystals.Ground.ColumnGaussRellich

/-!
# Ball mass of the tagged column against its Gaussian mass

For a ground cell `E`, a physical centre `c` and the column density
`n(x) = ‖F_E(c + x)‖²` (`rellichDensity` on the periodic lift of the supercell),
`ball_mass_le_gauss` proves, for `t > 0` and any `B`,

  `∫_{B_{Bt}(0)} n ≤ e^{B²/2} M_E(t)`,   `M_E(t) = ∫ k_t n`,

with `n` integrable on the ball. On the ball `k_t(x) = exp(-|x|²/(2t²)) ≥ e^{-B²/2}`, and
`M_E(t)` is the Gaussian integral of `n` (`GroundCell.gaussMass_toReal_eq_integral`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-- On the ball `B_{Bt}(0)` the Gaussian weight is at least `e^{-B²/2}`:
`1 ≤ e^{B²/2} k_t(x)`. -/
private theorem one_le_gaussian_factor {B t : ℝ} (ht : 0 < t) {x : Phys}
    (hx : x ∈ ball (0 : Phys) (B * t)) :
    1 ≤ Real.exp (B ^ 2 / 2) * gaussKernel t x := by
  have hlt : ‖x‖ < B * t := by rwa [mem_ball, dist_zero_right] at hx
  have hsq : ‖x‖ ^ 2 ≤ B ^ 2 * t ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) hlt.le 2
  have hdiv : ‖x‖ ^ 2 / (2 * t ^ 2) ≤ B ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg t]
  unfold gaussKernel
  rw [← Real.exp_add, ← Real.exp_zero]
  apply Real.exp_le_exp.2
  rw [neg_div]
  linarith

/-- Ball mass against the Gaussian integral for any nonnegative `n` with `k_t n` integrable. -/
theorem ballMass_le_gaussian_integral {n : Phys → ℝ} {B t : ℝ} (ht : 0 < t) (hn0 : ∀ x, 0 ≤ n x)
    (hw : Integrable fun x => gaussKernel t x * n x) :
    IntegrableOn n (ball (0 : Phys) (B * t)) ∧
      ∫ x in ball (0 : Phys) (B * t), n x ≤
        Real.exp (B ^ 2 / 2) * ∫ x, gaussKernel t x * n x := by
  have hkc : Continuous fun x : Phys => gaussKernel t x := by unfold gaussKernel; fun_prop
  have hmeas : AEStronglyMeasurable n volume := by
    have h := hw.aestronglyMeasurable.mul
      (hkc.inv₀ fun x => (gaussKernel_pos t x).ne').aestronglyMeasurable
    refine h.congr (ae_of_all _ fun x => ?_)
    change gaussKernel t x * n x * (gaussKernel t x)⁻¹ = n x
    rw [mul_comm (gaussKernel t x), mul_assoc, mul_inv_cancel₀ (gaussKernel_pos t x).ne',
      mul_one]
  have hbound : ∀ x ∈ ball (0 : Phys) (B * t),
      n x ≤ Real.exp (B ^ 2 / 2) * (gaussKernel t x * n x) := fun x hx => by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hn0 x) (one_le_gaussian_factor ht hx)
  have hint : IntegrableOn n (ball (0 : Phys) (B * t)) := by
    refine Integrable.mono' (hw.const_mul (Real.exp (B ^ 2 / 2))).integrableOn hmeas.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
    rw [Real.norm_of_nonneg (hn0 x)]
    exact hbound x hx
  refine ⟨hint, ?_⟩
  calc ∫ x in ball (0 : Phys) (B * t), n x
      ≤ ∫ x in ball (0 : Phys) (B * t), Real.exp (B ^ 2 / 2) * (gaussKernel t x * n x) :=
        setIntegral_mono_on hint (hw.const_mul _).integrableOn measurableSet_ball hbound
    _ = Real.exp (B ^ 2 / 2) * ∫ x in ball (0 : Phys) (B * t), gaussKernel t x * n x :=
        integral_const_mul _ _
    _ ≤ Real.exp (B ^ 2 / 2) * ∫ x, gaussKernel t x * n x :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hw
          (ae_of_all _ fun x => mul_nonneg (gaussKernel_pos t x).le (hn0 x)))
          (Real.exp_pos _).le

/-- **Ball mass against the Gaussian mass**: for `t > 0`, the column density
`n(x) = rellichDensity (c + x)` is integrable on `B_{Bt}(0)` and
`∫_{B_{Bt}(0)} n ≤ e^{B²/2} M_E(t)`. -/
theorem ball_mass_le_gauss {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c : Phys) (B t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun x => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)))
        (ball (0 : Phys) (B * t)) ∧
      ∫ x in ball (0 : Phys) (B * t), E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))
        ≤ Real.exp (B ^ 2 / 2) * (E.gaussMass c t).toReal := by
  have hlift : ∀ x, (Λ.supercell l hl).lift E.rellichDensity (c + x) =
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) := fun x => rfl
  have hkc : Continuous fun x : Phys => gaussKernel t x := by unfold gaussKernel; fun_prop
  have hw : Integrable fun x : Phys =>
      gaussKernel t x * (Λ.supercell l hl).lift E.rellichDensity (c + x) :=
    integrable_gauss_mul_lift (Λ.supercell l hl) c ht zero_le_one (φ := gaussKernel t) hkc
      (fun x => by rw [abs_of_pos (gaussKernel_pos t x), one_mul]) (E.rellich_isLaplacian).1
  have hmass := E.gaussMass_toReal_eq_integral c ht
  simp only [hlift] at hw hmass
  rw [hmass]
  exact ballMass_le_gaussian_integral ht (fun x => sq_nonneg _) hw

end ThermalCrystals.Ground
