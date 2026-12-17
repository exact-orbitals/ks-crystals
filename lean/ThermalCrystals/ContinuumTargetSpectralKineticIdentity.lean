import ThermalCrystals.ContinuumTargetSpectralKinetic

/-! Strong passage of the actual physical kinetic density in real cell L². -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open Passage ForwardRegularity
local notation "V" => Lp ℝ 2 μcell

/-- One half of the sum over all three physical derivative components. -/
def kineticFibre {L : Lattice} {v : V} {k : BZ} (E : Eigenbasis L v k.val) (β μ : ℝ) : V :=
  (1/2:ℝ) • ∑ a, gradientDiagonal E β μ a

/-- Exact spatial kinetic density of the same orbitals, with the physical
half factor and every physical derivative component. -/
theorem kineticFibre_ae {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : V} {k : BZ}
    (E : Eigenbasis L v k.val) :
    (kineticFibre E β μ : Cell → ℝ) =ᵐ[μcell] fun x => (1/2:ℝ) * ∑ a : Fin 3,
      ∑' i, fd β μ (E.ε i)*‖Quotient.covGrad L k.val (E.eigen i).1.1 a x‖^2 := by
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (∑ a, gradientDiagonal E β μ a),
    Lp.coeFn_fun_finsetSum Finset.univ (fun a => gradientDiagonal E β μ a),
    ae_all_iff.mpr (fun a => gradientDiagonal_ae (μ:=μ) hβ E a)] with x hx hs hi
  change ((1/2:ℝ) • ∑ a, gradientDiagonal E β μ a : V) x = _
  rw [hx]
  change (1/2:ℝ)*(∑ a, gradientDiagonal E β μ a : V) x = _
  rw [hs]
  exact congrArg ((1/2:ℝ)* ·) (Finset.sum_congr rfl fun a _ => hi a)

end ThermalCrystals.ContinuumTarget
