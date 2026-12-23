module

public import ThermalCrystals.ForceBalanceSpectatorCancellation
public import ThermalCrystals.ForceBalanceFourierTest
public import ThermalCrystals.ForceBalanceGradientPair
public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights

/-! # The Coulomb energy times a Gibbs eigenfunction -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.Interacting
open ForceBalance
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The Coulomb energy times the eigenfunction, defined in `L²` by the eigenvalue equation. -/
def GibbsCell.coulombKet (B : GibbsCell M β l hl) (n : ℕ) : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) :=
  (B.levels.energy n : ℂ) • B.ψ n - sectorKinOp _ (B.ψ n) (B.graph n)

/-- It is almost everywhere the product of the Coulomb energy and the eigenfunction. -/
theorem GibbsCell.coulombKet_ae (B : GibbsCell M β l hl) (n : ℕ) :
    ⇑(B.coulombKet n) =ᵐ[fermionConfigMeasure (Λ.supercell l hl) _] fun x =>
      (coulomb M l hl B.green x : ℂ) * B.ψ n x := by
  let T := sectorKinOp (Λ.supercell l hl) (B.ψ n) (B.graph n)
  filter_upwards [Lp.coeFn_sub ((B.levels.energy n : ℂ) • B.ψ n) T,
    Lp.coeFn_smul (B.levels.energy n : ℂ) (B.ψ n), B.eigen n] with x hd hs he
  change (((B.levels.energy n:ℂ) • B.ψ n - T) x) = _
  rw [hd,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul]
  change T x + _ = _ at he
  linear_combination -he

end ThermalCrystals.Interacting
