import ThermalCrystals.Ground.RadialPrimitiveTestedCusp
import ThermalCrystals.Ground.SobolevTraceTaylor

/-! # Generic leaves for the leading cusp of Theorem J

The leading cusp of Theorem J needs three generic facts about functions on `ℝ³`. They carry no
physics. Each is stated as a `Prop`, so it can be proved on its own.

* `theoremJ_cusp_c1Limit_statement`. Suppose a sequence converges pointwise on a ball, and
  its derivatives are uniformly bounded and uniformly ½-Hölder there. Then the limit is
  differentiable on the ball, and its derivative has the same bound and the same modulus.
* `theoremJ_cusp_jetC1_statement`. The ball-average representative of a Hilbert–Sobolev
  jet of order three in `ℝ³` is differentiable everywhere. Its derivative is given by the
  representatives of the first-order jets.
* `theoremJ_cusp_radialTests_statement`. The weak Coulomb equation
  `-½ Δψ - (ζ/|x|) ψ = q` on a ball, tested with smooth compactly supported functions, gives the
  four low-mode radial identities `LowModeRadialTests ζ R ψ q`. These identities are what
  `physical_local_cusps_of_radial_tests` consumes.
-/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

/-- A `C^{1,1/2}`-bounded sequence that converges pointwise on a ball has a limit that is
differentiable on the ball. The limit derivative keeps the uniform bound `M` and the ½-Hölder
modulus `M √|x - y|`. -/
def theoremJ_cusp_c1Limit_statement : Prop :=
  ∀ {R M : ℝ} (f : ℕ → Phys → ℂ) (D : ℕ → Phys → Phys →L[ℝ] ℂ) (g : Phys → ℂ),
    (∀ n, ∀ x ∈ ball (0 : Phys) R, HasFDerivAt (f n) (D n x) x) →
    (∀ n, ∀ x ∈ ball (0 : Phys) R, ‖D n x‖ ≤ M) →
    (∀ n, ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖D n x - D n y‖ ≤ M * Real.sqrt ‖x - y‖) →
    (∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∃ Dg : Phys → Phys →L[ℝ] ℂ,
      (∀ x ∈ ball (0 : Phys) R, HasFDerivAt g (Dg x) x) ∧
      (∀ x ∈ ball (0 : Phys) R, ‖Dg x‖ ≤ M) ∧
      (∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
        ‖Dg x - Dg y‖ ≤ M * Real.sqrt ‖x - y‖)

/-- For a Hilbert–Sobolev jet of order three in `ℝ³`, the ball-average representative of
the function is differentiable at every point. Its derivative in the direction `v` is
`Σⱼ vⱼ • hilbertRep (J [j]) x`. The ½-Hölder bound for these first-order representatives is
already proved as `jet_grad_holder`. -/
def theoremJ_cusp_jetC1_statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
    IsHilbertSobolevJet 3 J → ∀ x : Phys,
      HasFDerivAt (hilbertRep (J []))
        (∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight (hilbertRep (J [j]) x)) x

/-- The weak Coulomb equation `-½ Δψ - (ζ/|x|) ψ = q` on `ball 0 R` gives the low-mode
radial identities. Here `ψ` is `C¹` after the cusp gauge `exp (ζ|x|)`, and `q` is continuous. The
equation is tested against every smooth real function with compact support in the ball. -/
def theoremJ_cusp_radialTests_statement : Prop :=
  ∀ {ζ R : ℝ}, 0 < R → ∀ ψ q : Phys → ℂ,
    ContDiffOn ℝ 1 (fun x => Real.exp (ζ * ‖x‖) • ψ x) (ball 0 R) →
    ContinuousOn q (ball 0 R) →
    (∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • ψ x) =
        ∫ x, φ x • q x) →
    LowModeRadialTests ζ R ψ q

end ThermalCrystals.Ground
