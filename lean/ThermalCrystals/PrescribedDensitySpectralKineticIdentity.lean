module

public import ThermalCrystals.PrescribedDensitySpectralKinetic

/-! The kinetic energy density of one Bloch fibre. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit ForwardRegularity
local notation "V" => Lp ℝ 2 μcell

/-- The kinetic energy density `½ Σᵢ f(εᵢ) |(∇ + ik) φᵢ|²` of a fibre, in `L²`. -/
def kineticFibre {L : Lattice} {v : V} {k : BZ} (E : Eigenbasis L v k.val) (β μ : ℝ) : V :=
  (1/2:ℝ) • ∑ a, gradientDiagonal E β μ a

/-- The pointwise formula for the kinetic energy density, almost everywhere. -/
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

end ThermalCrystals.PrescribedDensity
