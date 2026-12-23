module

public import ThermalCrystals.ForceBalanceModeEquation
public import ThermalCrystals.ForceBalanceGibbsStressSum

/-! # The term of a function in the force balance of one eigenstate -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "Mode" => Fin 3 → ℤ
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl

/-- The term of the functions `V i` in the force balance of the eigenstate `t`, at frequency `m`
and in direction `j`, summed over the electrons and divided by the number of unit cells. -/
def StateMixture.forceTerm (B : StateMixture M β l hl) (m : Mode) (j : Fin 3) (t : ℕ)
    (V : Fin N → SectorConfig N → ℝ) : ℂ :=
  let k := l • (-m)
  let a := I*(L.momentum 0 (-m) j:ℂ)
  let D i := WeightedDerivatives.first S (B.ψ t) i j
  (((l:ℝ)^3)⁻¹ * B.weight t:ℝ) * ∑ i : Fin N, ∫ x,
    (V i x:ℂ)*tagMode i k x*
      (a*(conj (B.ψ t x)*B.ψ t x) + conj (D i x)*B.ψ t x + conj (B.ψ t x)*D i x)
      ∂fermionConfigMeasure S N

end ThermalCrystals.Interacting
