import ThermalCrystals.FermiDirac
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Fully parenthesized expansion of the grand potential, including
chemical potential and entropy separately. -/
theorem grand_potential_expansion {ι : Type*} (β μ : ℝ) (ε a : ι → ℝ)
    (he : Summable fun i => ε i * a i) (hm : Summable a)
    (hS : Summable fun i => fdEntropy (a i)) :
    (∑' i, ((ε i - μ) * a i - fdEntropy (a i) / β)) =
      ((∑' i, ε i * a i) - (∑' i, fdEntropy (a i)) / β) - μ * (∑' i, a i) := by
  have hh : (fun i => (ε i - μ) * a i - fdEntropy (a i) / β) =
      fun i => (ε i * a i - μ * a i) - fdEntropy (a i) / β := by funext i; ring
  rw [hh, (he.sub (hm.mul_left μ)).tsum_sub (hS.div_const β), he.tsum_sub (hm.mul_left μ),
    hm.tsum_mul_left, tsum_div_const]
  ring
end ThermalCrystals.Uniqueness
