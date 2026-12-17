import ThermalCrystals.Ground.RadialPrimitiveEquation
import ThermalCrystals.Ground.RadialPrimitiveWeak

/-! # The tested radial Coulomb equation implies the classical projected ODE away from zero -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 1300000 in
/-- The radial variational identity with its physical s² Jacobian restores
the second derivative on every positive radius. The first derivative and
the source need only be continuous on the punctured interval. -/
theorem projectedCoulombODE_of_radial_tests {d : ℕ} {ζ R : ℝ} {p dp q : ℝ → H}
    (hp : ∀ t ∈ Ioo 0 R, HasDerivAt p (dp t) t)
    (hdp : ContinuousOn dp (Ioo 0 R)) (hq : ContinuousOn q (Ioo 0 R))
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 R →
      (∫ s, deriv φ s • (s^2 • dp s)) =
        -∫ s, φ s • ((((d:ℝ)*(d+1)-2*ζ*s) • p s) - (2*s^2) • q s)) :
    ProjectedCoulombODE d ζ R p dp
      (fun s => (((d:ℝ)*(d+1)/s^2)-2*ζ/s) • p s - (2/s) • dp s - (2:ℝ) • q s) q := by
  let A (s : ℝ) := s^2 • dp s
  let B (s : ℝ) := (((d:ℝ)*(d+1)-2*ζ*s) • p s) - (2*s^2) • q s
  have ac : ContinuousOn A (Ioo 0 R) := (continuousOn_id.pow _).smul hdp
  have pc : ContinuousOn p (Ioo 0 R) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have bc : ContinuousOn B (Ioo 0 R) :=
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).smul pc).sub
      ((continuousOn_const.mul (continuousOn_id.pow _)).smul hq)
  refine ⟨hp,fun s hs => ?_,fun _ _ => rfl⟩
  have flux := radialPrimitive_hasDerivAt_of_weak isOpen_Ioo Ioo_subset_Ioi_self ac bc htest hs
  have hn : s ≠ 0 := hs.1.ne'
  have quotient := (((hasDerivAt_id s).pow 2).inv (by simpa using pow_ne_zero 2 hn)).smul flux
  have eqn : dp =ᶠ[𝓝 s] (fun t => (t^2)⁻¹ • A t) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi (0:ℝ) from hs.1)] with t ht
    simp only [A,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 (mem_Ioi.mp ht).ne'),one_smul]
  apply (quotient.congr_of_eventuallyEq eqn).congr_deriv
  simp only [A,B,Pi.inv_apply,Pi.pow_apply,id_eq]
  match_scalars <;> field_simp <;> ring

end ThermalCrystals.Ground
