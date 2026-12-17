import ThermalCrystals.Uniqueness.Operator
import ThermalCrystals.Uniqueness.Weighted
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Countable spectral Gibbs inequality for an arbitrary complete competitor
basis. The coupling is the actual squared-overlap energy, not just diagonal data.
All energy and entropy sums are genuinely summable. -/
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

/-- The countable spectral Gibbs principle is strict at the level of the whole
nuclear density operator, even when eigenspaces are degenerate. -/
theorem gibbs_operator_eq_iff {ι η : Type*} (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis η ℂ H) {β μ : ℝ} (hβ : 0 < β) (ε : ι → ℝ) (a : η → ℝ)
    (ha : ∀ j, a j ∈ Icc 0 2) (htrace : Summable a)
    (hfd : Summable fun i => fd β μ (ε i))
    (hF : Summable fun i => (ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)
    (hE : Summable fun p : ι × η => overlap b c p.1 p.2 * ((ε p.1 - μ) * a p.2))
    (hS : Summable fun j => fdEntropy (a j)) :
    (∑' i, ((ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)) =
      ((∑' p : ι × η, overlap b c p.1 p.2 * ((ε p.1 - μ) * a p.2)) -
        (∑' j, fdEntropy (a j)) / β) ↔
      occupationOperator b (fun i => fd β μ (ε i)) hfd = occupationOperator c a htrace := by
  obtain ⟨hs, heq⟩ := weighted_grand_potential β μ (overlap b c)
    (overlap_nonneg b c) (overlap_column b c) ε a hE hS
  rw [← heq, weighted_gibbs_eq_iff hβ (overlap b c) (overlap_nonneg b c)
    (overlap_row b c) ε a ha hF hs, occupationOperator_eq_iff]
  constructor <;> intro h i j hij <;> exact (h i j hij).symm

/-- Strict inequality for every distinct density operator. -/
theorem gibbs_operator_lt {ι η : Type*} (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis η ℂ H) {β μ : ℝ} (hβ : 0 < β) (ε : ι → ℝ) (a : η → ℝ)
    (ha : ∀ j, a j ∈ Icc 0 2) (htrace : Summable a)
    (hfd : Summable fun i => fd β μ (ε i))
    (hF : Summable fun i => (ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)
    (hE : Summable fun p : ι × η => overlap b c p.1 p.2 * ((ε p.1 - μ) * a p.2))
    (hS : Summable fun j => fdEntropy (a j))
    (hne : occupationOperator b (fun i => fd β μ (ε i)) hfd ≠ occupationOperator c a htrace) :
    (∑' i, ((ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)) <
      (∑' p : ι × η, overlap b c p.1 p.2 * ((ε p.1 - μ) * a p.2)) -
        (∑' j, fdEntropy (a j)) / β := by
  refine lt_of_le_of_ne (gibbs_operator_le b c hβ ε a ha hF hE hS) ?_
  intro heq
  exact hne ((gibbs_operator_eq_iff b c hβ ε a ha htrace hfd hF hE hS).mp heq)
end ThermalCrystals.Uniqueness
