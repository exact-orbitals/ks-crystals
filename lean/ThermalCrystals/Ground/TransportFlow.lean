import ThermalCrystals.Ground.SolenoidalFlow
import ThermalCrystals.Ground.TransportFields

/-!
# The flows of the six transport fields

This file joins the general flow layer (`SolenoidalFlow`) with the six compactly supported
divergence-free fields (`TransportFields`).

* `FlowField.const_smul`, `IsFlowOf.const_smul`: scaling a field by `r` scales its derivative
  bounds by `|r|` and reparametrises its flow by `t ↦ r * t`.
* `exists_flowField_field`: for `0 < ℓ ≤ D` every transport field `field c D ℓ a` is a flow field.
* `flow c D ℓ a`: its global flow, with `isFlowOf_flow`.
* Structure: `flow_zero`, `flow_neg_apply`, `flow_eq_self` (identity outside the open ball of
  radius `2D`), `flow_mapsTo_closedBall`, `flow_contDiff`, `flow_measurePreserving`.
* `flow_bounds`: for `‖a‖ ≤ 1`, with one constant independent of the centre, the scales and the
  coefficient vector: `‖φ_t x - x‖ ≤ C |t|`, `‖Dφ_t - 1‖ ≤ exp (C |t| / ℓ) - 1`, and the
  displacement expansion (C7)
  `‖φ_t x - (x + t χ_D(x) Z_a(x))‖ ≤ C (|t| ℓ / D + t² / ℓ)`.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace ThermalCrystals.Ground

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E} {K K₂ : ℝ}

/-- Scaling a flow field by a constant scales both derivative bounds. -/
theorem FlowField.const_smul (hv : FlowField v K K₂) (r : ℝ) :
    FlowField (fun x => r • v x) (|r| * K) (|r| * K₂) := by
  have h1 : fderiv ℝ (fun x => r • v x) = fun x => r • fderiv ℝ v x := by
    funext x
    exact fderiv_fun_const_smul (hv.differentiable x) r
  refine ⟨hv.contDiff.const_smul r, fun x => ?_, fun x => ?_⟩
  · rw [h1, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv.fderiv_le x) (abs_nonneg r)
  · rw [h1, fderiv_fun_const_smul (hv.differentiable_fderiv x) r, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv.fderiv_fderiv_le x) (abs_nonneg r)

/-- Enlarging the derivative bounds keeps a flow field. -/
theorem FlowField.mono (hv : FlowField v K K₂) {K' K₂' : ℝ} (hK : K ≤ K') (hK₂ : K₂ ≤ K₂') :
    FlowField v K' K₂' :=
  ⟨hv.contDiff, fun x => (hv.fderiv_le x).trans hK, fun x => (hv.fderiv_fderiv_le x).trans hK₂⟩

end Scaling

namespace Transport

variable {c : Phys} {D ℓ : ℝ} {a : Coeff}

/-- The transport fields are flow fields, with constants uniform over the unit coefficient
ball. -/
theorem exists_field_flowField : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Phys) (D ℓ : ℝ) (a : Coeff),
    0 < ℓ → ℓ ≤ D → ‖a‖ ≤ 1 →
      FlowField (field c D ℓ a) (C / ℓ) (C / ℓ ^ 2) ∧ ∀ x, ‖field c D ℓ a x‖ ≤ C := by
  obtain ⟨C, hC⟩ := field_bounds
  refine ⟨max C 0, le_max_right _ _, fun c D ℓ a hℓ hD ha => ⟨⟨?_, fun x => ?_, fun x => ?_⟩,
    fun x => ?_⟩⟩
  · exact mod_cast contDiff_infty.1 (contDiff_field c D ℓ a) 2
  · exact (hC c D ℓ a hℓ hD ha x).2.1.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hℓ.le)
  · exact (hC c D ℓ a hℓ hD ha x).2.2.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hℓ.le 2))
  · exact (hC c D ℓ a hℓ hD ha x).1.trans (le_max_left _ _)

/-- Every transport field with `0 < ℓ ≤ D` is a flow field. -/
theorem exists_flowField_field (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) :
    ∃ K K₂ : ℝ, FlowField (field c D ℓ a) K K₂ := by
  obtain ⟨C, -, hC⟩ := exists_field_flowField
  have hr : 0 < ‖a‖ + 1 := by positivity
  have hb : ‖(‖a‖ + 1)⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_one₀ hr]
    linarith
  have hfield : field c D ℓ a = fun x => (‖a‖ + 1) • field c D ℓ ((‖a‖ + 1)⁻¹ • a) x := by
    funext x
    rw [← field_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hfield]
  exact ⟨_, _, (hC c D ℓ _ hℓ hD hb).1.const_smul (‖a‖ + 1)⟩

open Classical in
/-- The global flow of the transport field `field c D ℓ a` (the identity family when the scales
are out of range). -/
def flow (c : Phys) (D ℓ : ℝ) (a : Coeff) : ℝ → Phys → Phys :=
  if h : ∃ φ, IsFlowOf (field c D ℓ a) φ then h.choose else fun _ x => x

theorem isFlowOf_flow (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) :
    IsFlowOf (field c D ℓ a) (flow c D ℓ a) := by
  obtain ⟨K, K₂, hv⟩ := exists_flowField_field c a hℓ hD
  have h : ∃ φ, IsFlowOf (field c D ℓ a) φ := exists_isFlowOf hv
  unfold flow
  split_ifs
  exact h.choose_spec

theorem flow_zero (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) (x : Phys) :
    flow c D ℓ a 0 x = x :=
  (isFlowOf_flow c a hℓ hD).zero x

theorem flow_neg_apply (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) (t : ℝ) (x : Phys) :
    flow c D ℓ a (-t) (flow c D ℓ a t x) = x := by
  obtain ⟨K, K₂, hv⟩ := exists_flowField_field c a hℓ hD
  exact (isFlowOf_flow c a hℓ hD).neg_apply hv t x

/-- The flow is the identity outside the open ball of radius `2D` about the centre. -/
theorem flow_eq_self (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) {x : Phys} (hx : 2 * D ≤ ‖x - c‖)
    (t : ℝ) : flow c D ℓ a t x = x := by
  obtain ⟨K, K₂, hv⟩ := exists_flowField_field c a hℓ hD
  exact (isFlowOf_flow c a hℓ hD).apply_of_eq_zero hv (field_eq_zero (hℓ.trans_le hD) hx) t

/-- The flow maps the closed ball of radius `2D` about the centre into itself. -/
theorem flow_mapsTo_closedBall (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) (t : ℝ) :
    MapsTo (flow c D ℓ a t) (Metric.closedBall c (2 * D)) (Metric.closedBall c (2 * D)) := by
  obtain ⟨K, K₂, hv⟩ := exists_flowField_field c a hℓ hD
  refine (isFlowOf_flow c a hℓ hD).mapsTo_closedBall hv (fun y hy => ?_) t
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
  exact field_eq_zero (hℓ.trans_le hD) hy.le

theorem flow_contDiff (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) (t : ℝ) :
    ContDiff ℝ 1 (flow c D ℓ a t) := by
  obtain ⟨K, K₂, hv⟩ := exists_flowField_field c a hℓ hD
  exact (isFlowOf_flow c a hℓ hD).contDiff_one hv t

theorem flow_continuous_uncurry (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) :
    Continuous fun p : ℝ × Phys => flow c D ℓ a p.1 p.2 := by
  obtain ⟨K, K₂, hv⟩ := exists_flowField_field c a hℓ hD
  exact (isFlowOf_flow c a hℓ hD).continuous_uncurry hv

/-- The flow preserves Lebesgue measure. -/
theorem flow_measurePreserving (c : Phys) (a : Coeff) (hℓ : 0 < ℓ) (hD : ℓ ≤ D) (t : ℝ) :
    MeasurePreserving (flow c D ℓ a t) (volume : Measure Phys) volume := by
  obtain ⟨K, K₂, hv⟩ := exists_flowField_field c a hℓ hD
  exact (isFlowOf_flow c a hℓ hD).measurePreserving hv
    (fun y => field_trace (hℓ.trans_le hD) hℓ) t

/-- **Uniform bounds for the transport flows** over the unit coefficient ball: displacement,
Jacobian, and the first-order displacement expansion (C7). -/
theorem flow_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Phys) (D ℓ : ℝ) (a : Coeff),
    0 < ℓ → ℓ ≤ D → ‖a‖ ≤ 1 → ∀ (t : ℝ) (x : Phys),
      ‖flow c D ℓ a t x - x‖ ≤ C * |t| ∧
      ‖fderiv ℝ (flow c D ℓ a t) x - ContinuousLinearMap.id ℝ Phys‖ ≤
        Real.exp (C / ℓ * |t|) - 1 ∧
      ‖flow c D ℓ a t x - (x + (t * cutoffAt c D x) • lead c ℓ a x)‖ ≤
        C * (|t| * ℓ / D + t ^ 2 / ℓ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_field_flowField
  obtain ⟨C₂, h₂⟩ := displacement_bound
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun c D ℓ a hℓ hD ha t x => ?_⟩
  have hφ := isFlowOf_flow c a hℓ hD
  obtain ⟨hv, hV⟩ := h₁ c D ℓ a hℓ hD ha
  have hv' : FlowField (field c D ℓ a) (max C₁ C₂ / ℓ) (C₁ / ℓ ^ 2) :=
    hv.mono (div_le_div_of_nonneg_right (le_max_left _ _) hℓ.le) le_rfl
  refine ⟨?_, hφ.norm_fderiv_sub_id_le hv' t x, ?_⟩
  · exact (hφ.norm_apply_sub_le hV t x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t))
  · have h := h₂ c D ℓ a hℓ hD ha (fun s => flow c D ℓ a s x) (fun s => hφ.hasDerivAt s x) t
    rw [hφ.zero x] at h
    refine h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
    have hDpos : 0 < D := hℓ.trans_le hD
    positivity

end Transport

end ThermalCrystals.Ground
