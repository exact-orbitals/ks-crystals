import ThermalCrystals.Ground.ColumnHardy

/-!
# Mathlib-level leaf for the y-shift of the 2B (`twoHole_conormal_tail_2B_statement`) tail chart

The y-words of the 2B tail are built from difference quotients of y-shifts. The chart fibre is
the y-H¹ graph of vectors supported in a fixed transverse set, which a translation does not
preserve, so the shift used on the chart is a translation followed by a smooth compactly
supported cutoff. This leaf says that the shifted and cut-off function stays in the Hilbert H¹
graph, with the Leibniz gradient.

* `ShiftCutoffGradient`: if `f : ℝ³ → B` is locally integrable with locally integrable Hilbert weak gradient
  `g`, then for every smooth compactly supported `η` and every shift `h`, the function
  `y ↦ η y • f (y + h)` has the weak gradient `y ↦ η y • g a (y + h) + ∂_a η y • f (y + h)`.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground

universe u

/-- **`ShiftCutoffGradient`: shift and cutoff preserve the Hilbert weak gradient.** -/
def shiftCutoffGradient_shiftCutoff_weakGradient_statement : Prop :=
  ∀ (B : Type u) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (f : Phys → B) (g : Fin 3 → Phys → B),
    LocallyIntegrable f volume → (∀ a, LocallyIntegrable (g a) volume) →
    HasHilbertWeakGradient f g →
    ∀ (η : Phys → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → ∀ h : Phys,
      HasHilbertWeakGradient (fun y => η y • f (y + h))
        (fun a y => η y • g a (y + h) + fderiv ℝ η y (EuclideanSpace.single a 1) • f (y + h))

end ThermalCrystals.Ground
