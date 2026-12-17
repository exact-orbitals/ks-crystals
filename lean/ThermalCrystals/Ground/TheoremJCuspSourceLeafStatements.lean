import ThermalCrystals.Ground.TheoremJCuspLeavesStatements

/-! # Generic leaves for the limit equation of the cusp of Theorem J

* `theoremJ_cusp_holderLimit_statement`. A sequence of functions on a ball in `ℝ³` that is
  uniformly bounded and uniformly ½-Hölder has a subsequence that converges at every point of the
  ball. The limit keeps the bound and the modulus. This is Arzelà–Ascoli.
* `theoremJ_cusp_weakLimit_statement`. Take a sequence that is uniformly bounded on a ball
  in `ℝ³`, almost everywhere strongly measurable there, and convergent at every point of the ball.
  Its Coulomb weak pairings `∫ (−½Δφ − (ζ/|x|)φ) tₙ` converge to the pairing of the limit. The same
  holds for the plain pairings `∫ φ tₙ`. This is dominated convergence: `1/|x|` is locally
  integrable in `ℝ³`.
-/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

/-- Arzelà–Ascoli for uniformly bounded, uniformly ½-Hölder sequences on a ball. -/
def theoremJ_cusp_holderLimit_statement : Prop :=
  ∀ {R M : ℝ} (f : ℕ → Phys → ℂ),
    (∀ n, ∀ x ∈ ball (0 : Phys) R, ‖f n x‖ ≤ M) →
    (∀ n, ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖f n x - f n y‖ ≤ M * Real.sqrt ‖x - y‖) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Phys → ℂ,
      (∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x))) ∧
      (∀ x ∈ ball (0 : Phys) R, ‖g x‖ ≤ M) ∧
      (∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R, ‖g x - g y‖ ≤ M * Real.sqrt ‖x - y‖)

/-- Coulomb weak pairings pass to bounded pointwise limits on a ball. -/
def theoremJ_cusp_weakLimit_statement : Prop :=
  ∀ {R M ζ : ℝ} (t : ℕ → Phys → ℂ) (u : Phys → ℂ),
    (∀ n, AEStronglyMeasurable (t n) (volume.restrict (ball (0 : Phys) R))) →
    (∀ n, ∀ x ∈ ball (0 : Phys) R, ‖t n x‖ ≤ M) →
    (∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => t n x) atTop (𝓝 (u x))) →
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      Tendsto (fun n => ∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • t n x)
          atTop (𝓝 (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • u x)) ∧
        Tendsto (fun n => ∫ x, φ x • t n x) atTop (𝓝 (∫ x, φ x • u x))

end ThermalCrystals.Ground
