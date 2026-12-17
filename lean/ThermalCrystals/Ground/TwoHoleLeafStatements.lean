import ThermalCrystals.Ground.SobolevTraceMixed
import ThermalCrystals.Ground.SobolevTraceBase
import ThermalCrystals.Ground.RadialHardy
import ThermalCrystals.Ground.DyadicAssembly
import ThermalCrystals.Ground.LogShellInterval
import ThermalCrystals.Ground.LogShellRadialNorm
import ThermalCrystals.Ground.SphericalHarmonicComplete
import ThermalCrystals.Ground.PartialWaveLift

/-!
# Self-contained generic leaf statements for two-hole lifted regularity (`LiftedDriftCommutator`, `LogShellTrace`)

Pure Hilbert-space and Euclidean Sobolev-analysis leaves cut out of the two-hole lift
(`2B -> 2G (`twoHole_lifted_sources_2G_statement`) -> receiver`), with no `GroundCell`, Ewald, or fermion-configuration imports:

* `LiftedDriftCommutator`:
  - `liftedDrift_liftedDrift_leibniz_commutator_statement`: iterated
    `X`-drift Leibniz commutator for radial mixed Sobolev jets on `PartialWaveSpace d x Phys`
    up to critical order `a = d + 3`, `beta <= 2`.
* `LogShellTrace`:
  - `logShellTrace_yCuspGauge_sobolevEquiv_statement`: `y`-cusp exponential gauge
    equivalence `y |-> exp(zeta * ||y||)` (for arbitrary `zeta : R`, covering both signs) on
    local `H^2(ball 0 s_0; K)` and compactly `y`-supported mixed `H_X^a H_y^2`.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground

/-- Ordered squared `L^2` seminorm on a domain `U` in `R^n` at derivative order `k` above `w`. -/
def localJetIntegral {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ℕ → List (Fin n) → ℝ
  | 0, w => ∫ x in U, ‖J w x‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))
  | k + 1, w => ∑ j : Fin n, localJetIntegral U J k (j :: w)

/-- Full squared `H^p(U; H)` norm of an ordered Cartesian jet on `U`. -/
def localJetNormSq {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1), localJetIntegral U J k []

/-- Iterated `X`-partial derivative of a scalar test function on `R^n x R^m`, ordered so that
`(-1)^|w| * integral (mixedTestDerivX w phi) f = integral phi (J w v)` for `IsMixedSobolevJet`. -/
def mixedTestDerivX {n m : ℕ} :
    List (Fin n) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  | [], φ => φ
  | i :: w, φ =>
      mixedTestDerivX w (fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ), 0))

/-- Unit radial drift field `X |-> ||X||^{-1} • X` on `PartialWaveSpace d` (vanishing at `0`). -/
def unitRadialDrift (d : ℕ) (X : PartialWaveSpace d) : PartialWaveSpace d :=
  (‖X‖⁻¹ : ℝ) • X

/-! ## Leaf `LiftedDriftCommutator`: origin point-mass removal and iterated `X`-drift Leibniz commutator -/

/-- **`LiftedDriftCommutator` (Part 1b): Iterated `X`-drift Leibniz commutator in mixed
`H_X^a H_y^beta(H)` (`1 <= a <= d + 3`, `beta <= 2`).**
For an `X`-radial mixed Sobolev jet `U` of order `(a, beta)` on `PartialWaveSpace d x Phys`,
the distributional `X`-derivative `D_X^{wX}` (`|wX| = a - 1`, `|wy| <= beta`) of the radial drift
`kappa * ((X / ||X||) . nabla_X (D_y^{wy} U))` across `{X = 0}` equals the principal drift
`kappa * ((X / ||X||) . nabla_X (D_X^{wX} D_y^{wy} U))` plus an `L^2` residual `R_res` controlled
by `C * |kappa| * ||U||_{H_X^a H_y^beta}`, with zero origin point mass (including `d = 0`). -/
def liftedDrift_liftedDrift_leibniz_commutator_statement : Prop :=
  ∀ (d a β : ℕ), 1 ≤ a → a ≤ d + 3 → β ≤ 2 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
        (κ : ℝ)
        (U : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → H),
        IsMixedSobolevJet a β U →
        (∃ profile : ℝ × Phys → H,
          ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
            U [] [] z = profile (‖z.1‖, z.2)) →
        ∀ (wX : List (Fin (2 * d + 3))) (wy : List (Fin 3)),
          wX.length = a - 1 → wy.length ≤ β →
          ∃ R_res : PartialWaveSpace d × Phys → H,
            MemLp R_res 2 (volume : Measure (PartialWaveSpace d × Phys)) ∧
            (∫ z, ‖R_res z‖ ^ 2 ∂(volume : Measure (PartialWaveSpace d × Phys)) ≤
              C * κ ^ 2 * mixedJetNormSq U a β) ∧
            ∀ φ : PartialWaveSpace d × Phys → ℝ,
              ContDiff ℝ ∞ φ → HasCompactSupport φ →
              (-1 : ℝ) ^ wX.length •
                  ∫ z, mixedTestDerivX wX φ z •
                    (κ • ∑ j : Fin (2 * d + 3), unitRadialDrift d z.1 j • U [j] wy z)
                    ∂(volume : Measure (PartialWaveSpace d × Phys)) =
                ∫ z, φ z •
                  ((κ • ∑ j : Fin (2 * d + 3), unitRadialDrift d z.1 j • U (j :: wX) wy z) +
                    R_res z)
                  ∂(volume : Measure (PartialWaveSpace d × Phys))

/-! ## Leaf `LogShellTrace`: `y`-cusp gauge equivalence on `H^2` -/

/-- **`LogShellTrace` (Part 2b): `y`-cusp exponential gauge equivalence on `H^2`.**
For every real `zeta` (covering both `exp(-zeta * ||y||)` and `exp(zeta * ||y||)`) and `s_0 > 0`,
multiplication by `y |-> exp(zeta * ||y||)` maps `IsHilbertSobolevJetOn (ball 0 s_0) 2` into itself
and preserves `y`-ball-supported mixed jets `IsMixedSobolevJet a 2` of any `X`-order `a`, with
squared norm bounded by `C(zeta, s_0)` times the original squared norm. -/
def logShellTrace_yCuspGauge_sobolevEquiv_statement : Prop :=
  ∀ (ζ s₀ : ℝ), 0 < s₀ →
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
        [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
        (J : List (Fin 3) → Phys → K),
        IsHilbertSobolevJetOn (ball (0 : Phys) s₀) 2 J →
        ∃ J_g : List (Fin 3) → Phys → K,
          (∀ y ∈ ball (0 : Phys) s₀, J_g [] y = Real.exp (ζ * ‖y‖) • J [] y) ∧
          IsHilbertSobolevJetOn (ball (0 : Phys) s₀) 2 J_g ∧
          localJetNormSq (ball (0 : Phys) s₀) J_g 2 ≤
            C * localJetNormSq (ball (0 : Phys) s₀) J 2) ∧
      (∀ (n a : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
        [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
        (U : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → K),
        IsMixedSobolevJet a 2 U →
        (∀ w v, w.length ≤ a → v.length ≤ 2 →
          ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × Phys)),
            s₀ < ‖z.2‖ → U w v z = 0) →
        ∃ U_g : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → K,
          (∀ z, U_g [] [] z = Real.exp (ζ * ‖z.2‖) • U [] [] z) ∧
          (∀ w v, w.length ≤ a → v.length ≤ 2 →
            ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × Phys)),
              s₀ < ‖z.2‖ → U_g w v z = 0) ∧
          IsMixedSobolevJet a 2 U_g ∧
          mixedJetNormSq U_g a 2 ≤ C * mixedJetNormSq U a 2)

end ThermalCrystals.Ground
