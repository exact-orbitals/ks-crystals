import ThermalCrystals.SharedCountCalibratedGradientCoeff
import ThermalCrystals.SharedCountCalibratedGradientCount

/-!
# The gradient transport of the physical block coordinates

`CalibratedWindow.RegionGradientTransport` (`SharedCountCalibratedGradientTransport`) is
the statement that the block coordinates of the physical fermion space carry an
unprojected gradient transport into the cube. This file proves it for every choice of
representative blocks, from the embedding and coefficient relation of
`SharedCountCalibratedGradientCoeff` and the count of `SharedCountCalibratedGradientCount`,
and concludes the inside chart of the physical block coordinates with no hypothesis.

* `CalibratedWindow.regionGradientTransport`: the gradient transport.
* `CalibratedWindow.region_inside_chart`: the inside chart
  for `w.regionAPI Jn hJ` with inside counts `cnt n = n`.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks BlobBudget BlockTransport

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

section Region
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

local instance gradientRegionFintypeIns (J : Finset (Fin w.D.N)) : Fintype (Ins J) :=
  Subtype.fintype (fun i => i ∈ J)
local instance gradientRegionFintypeOut (J : Finset (Fin w.D.N)) : Fintype (Out J) :=
  Subtype.fintype (fun i => ¬i ∈ J)

/-- **Gradient transport of the physical block coordinates.** For every choice of
representative blocks, the block coordinates of the physical fermion space carry an
unprojected gradient transport into the cube of side `2(2W+5) r`. -/
theorem regionGradientTransport : w.RegionGradientTransport Jn hJ :=
  w.regionGradientTransport_of_count Jn hJ (w.region_gradient_count Jn hJ)

/-- **The inside chart of the physical block coordinates**,
for `w.regionAPI Jn hJ` with inside counts `cnt n = n`, with no hypothesis:
countable inside bases with nonnegative levels, the partition bound with
`Z = calibratedZ`, and the kinetic bound of every chart basis built from them. -/
theorem region_inside_chart :
    ∃ (κ : Fin (w.D.N + 1) → Type)
      (ψ : ∀ n, HilbertBasis (κ n) ℂ (BlockIn w.D.S w.core Jn n)) (level : ∀ n, κ n → ℝ),
      (∀ n, Countable (κ n)) ∧ (∀ n k, 0 ≤ level n k) ∧
      (∀ (ε : Fin (w.D.N + 1) → Type) (ρ : Type) (x : (Σ n, ε n) ⊕ ρ),
        (∑' k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = x},
          ENNReal.ofReal (Real.exp (-(β/2) * chartLevel level k.1) /
            (max 1 (calibratedZ W β w.D.A w.D.r))^
              (chartCount (fun n : Fin (w.D.N + 1) => (n : ℕ)) k.1))) ≤ 1) ∧
      (∀ (ε : Fin (w.D.N + 1) → Type)
        (η : ∀ n, HilbertBasis (ε n) ℂ (BlockOut w.D.S w.core Jn n)) (ρ : Type)
        (c' : HilbertBasis ρ ℂ (FermionSpace w.D.S w.D.N)ᗮ),
        haveI : CompleteSpace (FermionSpace w.D.S w.D.N) :=
          (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
        (∑' q, ENNReal.ofReal ((inner ℂ ((w.regionAPI Jn hJ).chartBasis ψ η c' q)
            (w.D.T ((w.regionAPI Jn hJ).chartBasis ψ η c' q))).re * chartLevel level q)) ≤
          ENNReal.ofReal (w.D.insideKinetic / w.D.p)) :=
  w.region_inside_chart_of Jn hJ (w.regionGradientTransport Jn hJ)

end Region

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary
