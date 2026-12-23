module

public import ThermalCrystals.GibbsLocalizedOperator

/-! The energy of the localized Gibbs state, summed over finitely many eigenstates. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- For a finite set of eigenstates, the energy of the localized state is the sum over the
original eigenstates of their contributions, with the Gibbs weights divided by the normalization
`p`. -/
theorem GibbsCell.radialSelected_energy_cutoff (B : GibbsCell M β l hl)
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (hp : (B.truncatedLaw g) univ ≠ 0) (J : Finset ℕ) (shift : ℝ) :
    let T := B.radialSelectedOperator g hm hg
    let v := B.radialTruncatedEigenfunction g hm hg
    let p := ((B.truncatedLaw g) univ).toReal
    HasSum (fun n => ∑ j ∈ J, (B.levels.energy j-shift) *
      (‖inner ℂ (v n) (B.ψ j)‖^2 * canonicalGibbs B.levels n / p))
      (∑ j ∈ J, (B.levels.energy j-shift) * (inner ℂ (B.ψ j) (T (B.ψ j))).re) := by
  intro T v p
  apply hasSum_sum
  intro j _
  have htest := B.radialCutoff_entropy_test g hm hg hp (B.ψ j) (B.ortho.norm_eq_one j)
  have sums := htest.1
  have quad := (B.radialSelectedOperator_data g hm hg hp).2.2 (B.ψ j)
  rw [quad,Complex.ofReal_re]
  exact (sums.hasSum.div_const p).mul_left _

end ThermalCrystals.Interacting
