module

public import ThermalCrystals.Ground.TransportContactKernel

/-! # Annular estimate for a bounded remainder and finitely many Coulomb poles -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace ThermalCrystals.Ground.AveragedRotation

open Transport

private theorem truncated_inv_norm_le_twice_contactKernel {b : ℝ} (y : Phys) :
    (if ‖y‖ ≤ b then ‖y‖⁻¹ else 0) ≤ 2 * contactKernel (2 * b) y := by
  by_cases hy : ‖y‖ ≤ b
  · rw [ite_eq_left hy]
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h, inv_zero]
      exact mul_nonneg (by norm_num) (contactKernel_nonneg _ _)
    · have hinv : b⁻¹ ≤ ‖y‖⁻¹ := inv_anti₀ h hy
      have htwo : (2 * b)⁻¹ = b⁻¹ / 2 := by rw [mul_inv_rev]; ring
      have hk : ‖y‖⁻¹ - (2 * b)⁻¹ ≤ contactKernel (2 * b) y := le_max_left _ _
      linarith
  · rw [ite_eq_right hy]
    exact mul_nonneg (by norm_num) (contactKernel_nonneg _ _)

/-- A potential bounded by a constant plus finitely many truncated Coulomb poles, integrated over
the annulus against a density at a point shifted by at most `t`. The mass of the density controls
the constant part, its bound near the poles controls the singular part, uniformly in the shift. -/
theorem annular_shiftedPotential_le {ι : Type*} (sites : Finset ι) (R : ι → Phys) (Z : ι → ℝ)
    {annulus : Set Phys} (hAnn : MeasurableSet annulus) (U ρ : Phys → ℝ)
    (hU : Measurable U) (hρm : Measurable ρ)
    (hρ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ x)
    {b t B C D Cmass Ccharge : ℝ} (hb : 0 < b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hZ : ∀ i ∈ sites, 0 ≤ Z i)
    (hmass : Integrable (annulus.indicator ρ))
    (hmassBound : (∫ x, annulus.indicator ρ x) ≤ Cmass * D ^ 3)
    (hchargeBound : (∑ i ∈ sites, Z i) ≤ Ccharge * D ^ 3)
    (hnear : ∀ i ∈ sites, ∀ᵐ x ∂(volume : Measure Phys), ‖x - R i‖ ≤ b + t → ρ x ≤ C)
    (v : Phys) (hv : ‖v‖ ≤ t)
    (hpotential : ∀ᵐ x ∂(volume : Measure Phys), x ∈ annulus → |U (x + v)| ≤ B +
      ∑ i ∈ sites, Z i * (if ‖x + v - R i‖ ≤ b then ‖x + v - R i‖⁻¹ else 0)) :
    Integrable (annulus.indicator fun x => ρ x * |U (x + v)|) ∧
      (∫ x, annulus.indicator (fun x => ρ x * |U (x + v)|) x) ≤
        (B * Cmass + (2 * C * (2 * Real.pi / 3) * (2 * b)^2) * Ccharge) * D ^ 3 := by
  classical
  let K := fun (i : ι) (x : Phys) => Z i * (2 * C * contactKernel (2 * b) (x + v - R i))
  have hK i (hi : i ∈ sites) : Integrable (K i) := by
    have hkernel := (integrable_contactKernel (by positivity : 0 < 2 * b)).comp_add_right (v - R i)
    simpa only [K, sub_eq_add_neg, add_assoc] using (hkernel.const_mul (2 * C)).const_mul (Z i)
  have hsum : Integrable (fun x => ∑ i ∈ sites, K i x) := integrable_finsetSum sites hK
  have hM := (hmass.const_mul B).add hsum
  have hpt_i i (hi : i ∈ sites) : ∀ᵐ x ∂(volume : Measure Phys),
      ρ x * (Z i * (if ‖x + v - R i‖ ≤ b then ‖x + v - R i‖⁻¹ else 0)) ≤ K i x := by
    filter_upwards [hnear i hi] with x hx
    by_cases hxb : ‖x + v - R i‖ ≤ b
    · have hdist := norm_sub_le (x + v - R i) v
      have he : x + v - R i - v = x - R i := by abel
      rw [he] at hdist
      have hcap := hx (by linarith)
      have hk := truncated_inv_norm_le_twice_contactKernel (b := b) (x + v - R i)
      rw [ite_eq_left hxb] at hk ⊢
      change _ ≤ Z i * (2 * C * contactKernel (2 * b) (x + v - R i))
      calc
        _ = Z i * (ρ x * ‖x + v - R i‖⁻¹) := by ring
        _ ≤ Z i * (C * ‖x + v - R i‖⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcap (by positivity)) (hZ i hi)
        _ ≤ Z i * (C * (2 * contactKernel (2 * b) (x + v - R i))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hC) (hZ i hi)
        _ = _ := by ring
    · simp only [ite_eq_right hxb, mul_zero]
      exact mul_nonneg (hZ i hi) (mul_nonneg (by positivity) (contactKernel_nonneg _ _))
  have hpt_fin : ∀ᵐ x ∂(volume : Measure Phys), ∀ i ∈ sites,
      ρ x * (Z i * (if ‖x + v - R i‖ ≤ b then ‖x + v - R i‖⁻¹ else 0)) ≤ K i x :=
    (eventually_all_finset sites).mpr hpt_i
  let F := annulus.indicator fun x => ρ x * |U (x + v)|
  have hdom : ∀ᵐ x ∂(volume : Measure Phys),
      ‖F x‖ ≤ B * annulus.indicator ρ x + ∑ i ∈ sites, K i x := by
    filter_upwards [hρ, hpotential, hpt_fin] with x hx hpot hf
    by_cases ha : x ∈ annulus
    · rw [show F x = ρ x * |U (x + v)| from indicator_of_mem ha _, indicator_of_mem ha,
        Real.norm_of_nonneg (mul_nonneg hx (abs_nonneg _))]
      refine (mul_le_mul_of_nonneg_left (hpot ha) hx).trans ?_
      rw [mul_add, Finset.mul_sum, mul_comm (ρ x) B]
      exact add_le_add le_rfl (Finset.sum_le_sum hf)
    · rw [show F x = 0 from indicator_of_notMem ha _, indicator_of_notMem ha, norm_zero,
        mul_zero, zero_add]
      exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (hZ i hi) (mul_nonneg (by positivity) (contactKernel_nonneg _ _))
  have hF : Integrable F := hM.mono'
    ((hρm.mul ((hU.comp (measurable_id.add_const v)).abs)).indicator hAnn).aestronglyMeasurable hdom
  have hF₀ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ F x := by
    filter_upwards [hρ] with x hx
    by_cases ha : x ∈ annulus
    · simpa only [F, indicator_of_mem ha] using mul_nonneg hx (abs_nonneg (U (x + v)))
    · simp [F, indicator_of_notMem ha]
  refine ⟨hF, ?_⟩
  have hle := integral_mono_ae hF hM (by
    filter_upwards [hF₀, hdom] with x hfx hdx
    change F x ≤ B * annulus.indicator ρ x + ∑ i ∈ sites, K i x
    simpa only [Real.norm_of_nonneg hfx] using hdx)
  have hKi i : (∫ x, K i x) = (2 * C * (2 * Real.pi / 3) * (2 * b)^2) * Z i := by
    dsimp [K]
    rw [integral_const_mul, integral_const_mul,
      show (fun x : Phys => contactKernel (2 * b) (x + v - R i)) =
        (fun x => contactKernel (2 * b) (x + (v - R i))) from funext fun x => by rw [add_sub_assoc],
      integral_add_right_eq_self, integral_contactKernel_unweighted (by positivity)]
    ring
  change (∫ x, F x) ≤ ∫ x, B * annulus.indicator ρ x + ∑ i ∈ sites, K i x at hle
  rw [integral_add (hmass.const_mul B) hsum, integral_const_mul, integral_finsetSum sites hK] at hle
  simp_rw [hKi] at hle
  rw [← Finset.mul_sum] at hle
  refine hle.trans ((add_le_add (mul_le_mul_of_nonneg_left hmassBound hB)
    (mul_le_mul_of_nonneg_left hchargeBound (by positivity))).trans_eq ?_)
  ring

end ThermalCrystals.Ground.AveragedRotation
