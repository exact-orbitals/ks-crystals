import ThermalCrystals.Ground.SolenoidalFlowVolume

/-!
# The flow of a slow, smooth, divergence-free field (general ODE layer)

This module collects the three parts of the ODE layer:

* `ThermalCrystals.Ground.SolenoidalFlowBasic`: the predicates `IsFlowOf v φ` and
  `FlowField v K K₂`, global existence and uniqueness of the flow, the group law, Lipschitz
  dependence on the initial point, joint continuity, fixed points, translation equivariance and
  time reversal.
* `ThermalCrystals.Ground.SolenoidalFlowDeriv`: `C¹` dependence on the initial point, the
  variational equation, and the bounds `‖D(φ t) - id‖ ≤ exp (K |t|) - 1`,
  `‖D(φ t)‖ ≤ exp (K |t|)`.
* `ThermalCrystals.Ground.SolenoidalFlowVolume`: `det D(φ t) = 1` and preservation of Lebesgue
  measure when the derivative of the field is trace-free.

The theory is stated on a real Banach space `E` (finite-dimensional for the third part). The
section below checks that every statement applies verbatim to physical space
`Phys = EuclideanSpace ℝ (Fin 3)`.
-/

open MeasureTheory

noncomputable section

namespace ThermalCrystals.Ground

section PhysicalSpace

variable {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ}

example (hv : FlowField v K K₂) : ∃ φ, IsFlowOf v φ := exists_isFlowOf hv

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {γ : ℝ → Phys}
    (hγ : ∀ s, HasDerivAt γ (v (γ s)) s) : ∀ t, γ t = φ t (γ 0) :=
  hφ.eq_of_curve hv hγ

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {ψ : ℝ → Phys → Phys}
    (hψ : IsFlowOf v ψ) : φ = ψ :=
  hφ.unique hv hψ

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (s t : ℝ) (x : Phys) :
    φ (s + t) x = φ s (φ t x) :=
  hφ.add_apply hv s t x

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : Phys) :
    φ (-t) (φ t x) = x :=
  hφ.neg_apply hv t x

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) : Function.Bijective (φ t) :=
  hφ.bijective hv t

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x y : Phys) :
    ‖φ t x - φ t y‖ ≤ Real.exp (K * |t|) * ‖x - y‖ :=
  hφ.norm_sub_le hv t x y

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) :
    Continuous fun p : ℝ × Phys => φ p.1 p.2 :=
  hφ.continuous_uncurry hv

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) : Differentiable ℝ (φ t) :=
  hφ.differentiable hv t

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) : ContDiff ℝ 1 (φ t) :=
  hφ.contDiff_one hv t

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) :
    Continuous fun p : ℝ × Phys => fderiv ℝ (φ p.1) p.2 :=
  hφ.continuous_fderiv_uncurry hv

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : Phys) :
    HasDerivAt (fun s => fderiv ℝ (φ s) x)
      ((fderiv ℝ v (φ t x)).comp (fderiv ℝ (φ t) x)) t :=
  hφ.hasDerivAt_fderiv hv t x

example (hφ : IsFlowOf v φ) (x : Phys) : fderiv ℝ (φ 0) x = ContinuousLinearMap.id ℝ Phys :=
  hφ.fderiv_zero x

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : Phys) :
    ‖fderiv ℝ (φ t) x - ContinuousLinearMap.id ℝ Phys‖ ≤ Real.exp (K * |t|) - 1 :=
  hφ.norm_fderiv_sub_id_le hv t x

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : Phys) :
    ‖fderiv ℝ (φ t) x‖ ≤ Real.exp (K * |t|) :=
  hφ.norm_fderiv_le hv t x

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    (hdiv : ∀ x, LinearMap.trace ℝ Phys (fderiv ℝ v x : Phys →ₗ[ℝ] Phys) = 0) (t : ℝ)
    (x : Phys) : (fderiv ℝ (φ t) x).det = 1 :=
  hφ.det_fderiv hv hdiv t x

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    (hdiv : ∀ x, LinearMap.trace ℝ Phys (fderiv ℝ v x : Phys →ₗ[ℝ] Phys) = 0) (t : ℝ) :
    MeasurePreserving (φ t) volume volume :=
  hφ.measurePreserving hv hdiv t

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {x : Phys} (hx : v x = 0) (t : ℝ) :
    φ t x = x :=
  hφ.apply_of_eq_zero hv hx t

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {τ : Phys} (hτ : ∀ y, v (y + τ) = v y)
    (t : ℝ) (x : Phys) : φ t (x + τ) = φ t x + τ :=
  hφ.apply_add_of_periodic hv hτ t x

example (hφ : IsFlowOf v φ) {V : ℝ} (hV : ∀ y, ‖v y‖ ≤ V) (t : ℝ) (x : Phys) :
    ‖φ t x - x‖ ≤ V * |t| :=
  hφ.norm_apply_sub_le hV t x

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {c : Phys} {R : ℝ}
    (hout : ∀ y, y ∉ Metric.closedBall c R → v y = 0) (t : ℝ) :
    Set.MapsTo (φ t) (Metric.closedBall c R) (Metric.closedBall c R) :=
  hφ.mapsTo_closedBall hv hout t

example (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {τ : Phys} (hτ : ∀ y, v (y + τ) = v y)
    (t : ℝ) (x : Phys) : fderiv ℝ (φ t) (x + τ) = fderiv ℝ (φ t) x :=
  hφ.fderiv_add_of_periodic hv hτ t x

example (hv : FlowField v K K₂) : FlowField (fun x => -v x) K K₂ := hv.neg

example (hφ : IsFlowOf v φ) : IsFlowOf (fun x => -v x) (fun t => φ (-t)) := hφ.neg

end PhysicalSpace

/-! ## Sanity check: the definitions are satisfiable

A constant field is in the class with `K = K₂ = 0`, its derivative is trace-free, and its flow
is the translation `x ↦ x + t • c`. -/

section Sanity

example (c : Phys) : FlowField (fun _ : Phys => c) 0 0 := by
  refine ⟨contDiff_const, fun x => ?_, fun x => ?_⟩ <;> simp

example (c : Phys) : IsFlowOf (fun _ : Phys => c) (fun t x => x + t • c) := by
  refine ⟨fun x => by simp, fun t x => ?_⟩
  simpa using ((hasDerivAt_id t).smul_const c).const_add x

example (c : Phys) (x : Phys) :
    LinearMap.trace ℝ Phys (fderiv ℝ (fun _ : Phys => c) x : Phys →ₗ[ℝ] Phys) = 0 := by
  simp

end Sanity

end ThermalCrystals.Ground
