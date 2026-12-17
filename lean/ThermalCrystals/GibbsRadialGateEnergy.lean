import ThermalCrystals.GibbsRadialSelectedOperator

/-! # Finite spectral energy readout of a spatially selected canonical state -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- For arbitrary finite output energy readout, all original Gibbs columns
contribute with their original weights divided by the one gate success probability. -/
theorem GibbsCell.radialSelected_energy_cutoff (B : GibbsCell M β l hl)
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (hp : (B.radialGateLaw g) univ ≠ 0) (J : Finset ℕ) (shift : ℝ) :
    let T := B.radialSelectedOperator g hm hg
    let v := B.radialGatedKet g hm hg
    let p := ((B.radialGateLaw g) univ).toReal
    HasSum (fun n => ∑ j ∈ J, (B.levels.energy j-shift) *
      (‖inner ℂ (v n) (B.ψ j)‖^2 * canonicalGibbs B.levels n / p))
      (∑ j ∈ J, (B.levels.energy j-shift) * (inner ℂ (B.ψ j) (T (B.ψ j))).re) := by
  intro T v p
  apply hasSum_sum
  intro j _
  have htest := B.radialGate_entropy_test g hm hg hp (B.ψ j) (B.ortho.norm_eq_one j)
  have sums := htest.1
  have quad := (B.radialSelectedOperator_data g hm hg hp).2.2 (B.ψ j)
  rw [quad,Complex.ofReal_re]
  exact (sums.hasSum.div_const p).mul_left _

end ThermalCrystals.PhysicalBoundary
