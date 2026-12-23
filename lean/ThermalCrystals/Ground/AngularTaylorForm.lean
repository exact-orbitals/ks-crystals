module

public import ThermalCrystals.Ground.AngularTaylorSelection

/-! # Operator-norm Taylor control directly from scalar chart forms -/

@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Bounds of the derivatives of the scalar form give the Q-to-Q* norm of the
remainder, directly. The map P is the finite sum of the supplied Taylor coefficients:
its identifying equality is on scalar pairs, so norm differentiability of F as an
operator is unnecessary. -/
theorem angularTaylor_scalar_form_remainder {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F P : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) {U : Set Phys} (hU : IsOpen U) (n : ℕ)
    (x : Phys) (hseg : ∀ t ∈ Icc (0:ℝ) 1, t • x ∈ U) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ v w : Q, ContDiffOn ℝ (n+1) (fun z => F z v w) U)
    (hjet : ∀ t ∈ Icc (0:ℝ) 1, ∀ v w : Q,
      ‖iteratedFDeriv ℝ (n+1) (fun z => F z v w) (t • x)‖ ≤ C*‖v‖*‖w‖)
    (hP : ∀ v w : Q, P x v w = ∑ j ∈ Finset.range (n+1), angularTaylorTerm (fun z => F z v w) j x) :
    ‖F x-P x‖ ≤ C*‖x‖^(n+1)/(n.factorial:ℝ) := by
  let D := C*‖x‖^(n+1)/(n.factorial:ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD (norm_nonneg _))
  intro w
  have h := angularTaylor_remainder hU n (hs v w) x hseg (fun t ht => hjet t ht v w)
  rw [←hP v w] at h
  change ‖F x v w - P x v w‖ ≤ D*‖v‖*‖w‖
  dsimp [D]
  exact h.trans_eq (by ring)

end ThermalCrystals.Ground.ColumnRegularity
