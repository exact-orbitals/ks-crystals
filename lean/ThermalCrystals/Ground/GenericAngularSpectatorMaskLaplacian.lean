import ThermalCrystals.Ground.GenericMultiplierPeriodicSymbol
import ThermalCrystals.Ground.GenericTwoTagExteriorEnergy

/-! # Diagonal second physical derivatives of the periodic spectator mask -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

namespace SpectatorSymbol
open private slope proj slope_proj dir from ThermalCrystals.Ground.GenericMultiplierPeriodicSymbol

/-- A twice differentiable periodic physical lift supplies the diagonal second
derivatives used in the Fourier kinetic product rule. -/
def derivatives {S : Lattice} {n : ℕ} {f : (Fin n → Cell) → ℝ}
    (h : ContDiff ℝ 2 (lift S f)) : Derivatives S (rep S f (h.of_le (by norm_num))) := by
  let h₁ : ContDiff ℝ 1 (lift S f) := h.of_le (by norm_num)
  have hd (i : Fin n) (j : Fin 3) : ContDiff ℝ 1 (lift S (slope S f i j)) := by
    change ContDiff ℝ 1 (fun x => slope S f i j (proj S x))
    simp_rw [slope_proj h₁]
    exact (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  exact {
    d := (first h₁).d
    dd := fun i j => (first (hd i j)).d i j
    first := (first h₁).first
    second := fun i j => (first (hd i j)).first i j }

end SpectatorSymbol

/-- The genuine wide two-hole mask with its first and diagonal second physical
spectator derivatives, including the case of zero spectators. -/
def twoHoleSmoothDerivatives (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    Derivatives S (twoHoleSmoothRep n c R δ) := by
  let f := fun q : Fin n → Cell => ∏ i, twoHoleFactor c R δ (q i)
  have h : ContDiff ℝ 2 (SpectatorSymbol.lift S f) := by
    change ContDiff ℝ 2 (fun q : Fin n → Phys => ∏ i, twoHoleFactorPhys S c R δ (q i))
    apply contDiff_prod
    intro i _
    exact ((twoHoleFactorPhys_contDiff S c R δ).of_le (m:=2) (by simp)).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => Phys) i).contDiff
  exact SpectatorSymbol.derivatives h

end ThermalCrystals.Ground
