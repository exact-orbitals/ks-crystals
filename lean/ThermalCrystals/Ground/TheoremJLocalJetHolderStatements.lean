import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.DyadicAssembly

/-!
# Theorem J (R-inst): local Hölder embedding of `H²` jets on a ball (leaf statement)

The class B Hölder bound of the (R-inst) first-tag source remainder needs the receiver regularity
of the two-tag column on spheres, which the high-degree sphere bound gives as a local `H²` norm on the receiver ball
`ball 0 s_chart` (`localJetNormSq`). In `ℝ³`, `H² ⊂ C^{1/2}` locally:

* `local_jet_holder_statement`: a local Hilbert-valued Sobolev jet of order `2` on `ball 0 s` in
  `ℝ³` has, on the half ball, a continuous representative that is bounded and Hölder-`1/2`, with
  squared constants linear in the local squared norm.

Producer: multiply by a smooth cutoff `χ` equal to `1` on `ball 0 (s/2)` whose `tsupport` is compact and
contained in `ball 0 s` (Leibniz for jets; the cutoff derivatives are bounded by constants depending on `s`),
which gives a global jet `IsHilbertSobolevJet 2` with `hardyJetIntegral` bounded by
`C(s) · localJetNormSq (ball 0 s) J 2`, and apply `jet_holder` (`2 · 2 = 3 + 1`) and
`jet_embedding` (`3 < 2 · 2`) to it. The statement is generic.
-/

noncomputable section
open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

/-- **Local Hölder embedding of `H²(B_s; H)` in `ℝ³`.** -/
def local_jet_holder_statement : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 J →
      ∃ v : Phys → H, ContinuousOn v (ball (0 : Phys) (s / 2)) ∧
        (∀ᵐ y ∂(volume.restrict (ball (0 : Phys) (s / 2))), v y = J [] y) ∧
        ∀ y ∈ ball (0 : Phys) (s / 2), ∀ y' ∈ ball (0 : Phys) (s / 2),
          ‖v y‖ ^ 2 ≤ C * localJetNormSq (ball (0 : Phys) s) J 2 ∧
          ‖v y - v y'‖ ^ 2 ≤ C * ‖y - y'‖ * localJetNormSq (ball (0 : Phys) s) J 2

end ThermalCrystals.Ground
