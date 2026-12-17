import ThermalCrystals.Ground.RadialPrimitiveWeakODE
import ThermalCrystals.Ground.RadialPrimitiveProjectionLocal

/-! # Physical mean and dipole expansion from weak Coulomb radial tests -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The low-mode variational identity in physical radius has measure s² ds. -/
def LowModeRadialTests (ζ R : ℝ) (ψ q : Phys → H) : Prop :=
  ∀ k : SphIdx, k.1 ≤ 1 → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 R →
    (∫ s, deriv φ s • (s^2 • deriv (angCoeff k ψ) s)) =
      -∫ s, φ s • ((((k.1:ℝ)*(k.1+1)-2*ζ*s) • angCoeff k ψ s) - (2*s^2) • angCoeff k q s)

/-- Only four weak radial identities are needed. Local regularity and a centred
half-Hölder source give both physical waves, including their common centre. -/
theorem physical_local_cusps_of_radial_tests {R r ζ K : ℝ}
    (hr : 0 < r) (interior : r < R) (small : r ≤ 1) (hζ : 0 ≤ ζ) (hK : 0 ≤ K)
    (ψ q : Phys → H) (tested : LowModeRadialTests ζ R ψ q)
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • ψ x) (ball 0 R))
    (source : ContinuousOn q (ball 0 R)) (modulus : ∀ x ∈ ball 0 R, ‖q x-q 0‖ ≤ K*Real.sqrt ‖x‖) :
    let β (i : Fin 3) := deriv (angCoeff ⟨1,i⟩ (fun x => Real.exp (ζ*‖x‖) • ψ x)) 0
    ∃ C₀ ≥ (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ y ∈ ball (0:Phys) r,
      ‖partialWave 0 ψ y-(1-ζ*‖y‖) • ψ 0‖ ≤ C₀*‖y‖^2 ∧
      ‖partialWave 1 ψ y-(1-(ζ/2)*‖y‖) • reconstructedDipole β y‖ ≤ C₁*‖y‖^(5/2:ℝ) := by
  have hR : 0 < R := hr.trans interior
  have ode (k : SphIdx) (hk : k.1 ≤ 1) := by
    have cp := raw_angCoeff_contDiffOn_pos (ζ := ζ) k reg
    have cq := angCoeff_continuousOn_radius k source
    exact projectedCoulombODE_of_radial_tests
      (fun t ht => ((cp.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt)
      (cp.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp))
      (cq.mono (fun t ht => ⟨(neg_lt_zero.mpr hR).trans ht.1, ht.2⟩)) (tested k hk)
  exact physical_local_mean_dipole_cusps hr interior small hζ hK ψ q
    (ode ⟨0,0⟩ (by decide)) (fun i => ode ⟨1,i⟩ le_rfl) reg source modulus

end ThermalCrystals.Ground
