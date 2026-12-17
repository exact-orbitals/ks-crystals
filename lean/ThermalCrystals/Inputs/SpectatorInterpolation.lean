import ThermalCrystals.LocalSobolev

/-!
# Whole-space interpolation input for the spectator readout
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace ThermalCrystals

/-- The three-dimensional whole-space Gagliardo–Nirenberg inequality.
The exponents are `j = 0`,
`m = 2`, `q = r = 2`, `p = ∞`, and `a = 3/4` in Nirenberg, *On elliptic
partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13 (1959),
115–162, the interpolation inequalities. The inhomogeneous norm here is the
sum of the L² norms of the function and its first and second weak partials,
using the shared `MemH2On` interface on the whole space. The same
inequality for complex functions follows from applying the real inequality to
the two components and increasing the universal constant. -/
structure SpectatorInterpolation : Prop where
  bound : ∃ K > (0 : ℝ), ∀ (g : Phys → ℂ) (hg : MemH2On g univ),
    eLpNorm g ∞ volume ≤ ENNReal.ofReal
      (K * ‖hg.memLp.toLp g‖ ^ (1 / 4 : ℝ) * h2NormOn g univ ^ (3 / 4 : ℝ))

end ThermalCrystals
