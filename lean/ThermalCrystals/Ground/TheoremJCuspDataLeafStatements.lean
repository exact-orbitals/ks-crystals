import ThermalCrystals.Ground.TheoremJStatements
import ThermalCrystals.Ground.RadialPrimitiveTestedCusp

/-! # Generic leaf for the cusp data of Theorem J

* `theoremJ_cusp_cuspData_statement`. Take `ψ` continuous on `ℝ³`. On `ball 0 R`, assume
  `e^{ζ|x|} ψ` is differentiable with a ½-Hölder derivative, the four low-mode radial identities
  `LowModeRadialTests ζ R ψ q` hold, and the source `q` is continuous with
  `‖q(x) − q(0)‖ ≤ K √|x|`. Then `ψ` carries `CuspData ζ ψ β` for some `β`.

The mean and dipole fields follow from `physical_local_cusps_of_radial_tests`. Its dipole is
`reconstructedDipole`, a combination of the degree-one harmonics. That is a linear map, so it equals
`cornerParent_dipole β` for the vector `β` of its values on the coordinate vectors. The `rest`
field comes from the first-order Taylor expansion of `e^{ζ|x|} ψ` with a ½-Hölder remainder. The
partial waves of degree zero and one reproduce the affine part
`ψ(0)(1 − ζ|x|) + (Dψ̃(0)) x` up to `O(|x|²)`, and they keep `O(|x|^{3/2})` bounds
(`partialWave_one_isBigO`, `partialWave_one_radial_dipole` and `partialWave_zero_eq` in
`TheoremJDipoleAlgebra`).
-/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground

/-- Cusp data from `C^{1,1/2}` regularity after the cusp gauge, the low-mode radial
identities and a ½-Hölder source. -/
def theoremJ_cusp_cuspData_statement : Prop :=
  ∀ {ζ R K M : ℝ}, 0 < R → 0 ≤ ζ → 0 ≤ K → ∀ (ψ q : Phys → ℂ) (D : Phys → Phys →L[ℝ] ℂ),
    Continuous ψ →
    (∀ x ∈ ball (0 : Phys) R, HasFDerivAt (fun x => Real.exp (ζ * ‖x‖) • ψ x) (D x) x) →
    (∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R, ‖D x - D y‖ ≤ M * Real.sqrt ‖x - y‖) →
    LowModeRadialTests ζ R ψ q →
    ContinuousOn q (ball 0 R) →
    (∀ x ∈ ball (0 : Phys) R, ‖q x - q 0‖ ≤ K * Real.sqrt ‖x‖) →
    ∃ β : Fin 3 → ℂ, CuspData ζ ψ β

end ThermalCrystals.Ground
