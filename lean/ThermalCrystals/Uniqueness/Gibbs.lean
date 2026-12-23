module

public import ThermalCrystals.Uniqueness.Operator
public import ThermalCrystals.Uniqueness.Weighted

/-! The Gibbs variational inequality for occupations in a Hilbert basis. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The Fermi–Dirac occupations of the levels `ε` minimize the free energy among all occupations
of all Hilbert bases. -/
theorem gibbs_operator_le {ι η : Type*} (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis η ℂ H) {β μ : ℝ} (hβ : 0 < β) (ε : ι → ℝ) (a : η → ℝ)
    (ha : ∀ j, a j ∈ Icc 0 2)
    (hF : Summable fun i => (ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)
    (hE : Summable fun p : ι × η => overlap b c p.1 p.2 * ((ε p.1 - μ) * a p.2))
    (hS : Summable fun j => fdEntropy (a j)) :
    (∑' i, ((ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)) ≤
      (∑' p : ι × η, overlap b c p.1 p.2 * ((ε p.1 - μ) * a p.2)) -
        (∑' j, fdEntropy (a j)) / β := by
  obtain ⟨hs, heq⟩ := weighted_grand_potential β μ (overlap b c)
    (overlap_nonneg b c) (overlap_column b c) ε a hE hS
  rw [← heq]
  exact weighted_gibbs_le hβ (overlap b c) (overlap_nonneg b c) (overlap_row b c) ε a ha hF hs

end ThermalCrystals.Uniqueness
