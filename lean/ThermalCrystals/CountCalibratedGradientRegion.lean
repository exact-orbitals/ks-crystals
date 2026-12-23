module

public import ThermalCrystals.CountCalibratedGradientCoeff
public import ThermalCrystals.CountCalibratedGradientCount

/-! # The inside chart of the block coordinates

For every choice of representative blocks, the inside `L²` spaces embed isometrically into those
of a cube so that gradients in the inside labels become derivatives of plane waves. This gives
countable inside bases with nonnegative levels, the bound of the inside partition function, and
the bound of the mean level by the inside kinetic energy. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Interacting
open RegionBlocks Crowding BlockTransport

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

section Region
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

/-- **Gradient transport of the block coordinates.** For every choice of
representative blocks, the block coordinates of the antisymmetric space carry an
unprojected gradient transport into the cube of side `2(2W+5) r`. -/
theorem regionGradientTransport : w.RegionGradientTransport Jn hJ :=
  w.regionGradientTransport_of_count Jn hJ (w.region_gradient_count Jn hJ)

/-- **The inside chart of the block coordinates**: countable inside bases with
nonnegative levels, the partition bound with the constant `calibratedZ`, and the kinetic bound for
every chart basis built from them. -/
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
        (∑' q, ENNReal.ofReal ((inner ℂ ((w.regionCoordinates Jn hJ).chartBasis ψ η c' q)
            (w.D.T ((w.regionCoordinates Jn hJ).chartBasis ψ η c' q))).re * chartLevel level q)) ≤
          ENNReal.ofReal (w.D.insideKinetic / w.D.p)) := by
  obtain ⟨V₀, ⟨tr⟩⟩ := w.regionGradientTransport Jn hJ
  exact w.inside_chart_unprojected (w.regionCoordinates Jn hJ) (fun n => (n : ℕ)) _
    (w.regionFullTens Jn) V₀ tr

end Region

end CalibratedWindow

end ThermalCrystals.Interacting
