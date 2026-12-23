module

public import ThermalCrystals.Uniqueness.Kernel

/-! The Gibbs variational inequality for a doubly stochastic kernel. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The free energy of the Fermi–Dirac occupations is at most the average, with the weights `P`,
of the free energies of the levels `ε i` with the occupations `a j`. -/
theorem weighted_gibbs_le {ι η : Type*} {β μ : ℝ} (hβ : 0 < β)
    (P : ι → η → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, HasSum (P i) 1)
    (ε : ι → ℝ) (a : η → ℝ) (ha : ∀ j, a j ∈ Icc 0 2)
    (hf : Summable fun i => (ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)
    (hs : Summable fun p : ι × η => P p.1 p.2 *
      ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β)) :
    (∑' i, ((ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)) ≤
      ∑' p : ι × η, P p.1 p.2 * ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β) := by
  obtain ⟨hl, hleq⟩ := weighted_rows P hP hrow hf
  rw [← hleq]
  exact hl.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left
    (fd_gibbs hβ (ha p.2) μ (ε p.1)) (hP p.1 p.2)) hs

/-- The entropy term of this average is the sum of the entropies of the occupations `a j`, because
the columns of `P` sum to one. -/
theorem weighted_grand_potential {ι η : Type*} (β μ : ℝ) (P : ι → η → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, HasSum (fun i => P i j) 1)
    (ε : ι → ℝ) (a : η → ℝ)
    (hE : Summable fun p : ι × η => P p.1 p.2 * ((ε p.1 - μ) * a p.2))
    (hS : Summable fun j => fdEntropy (a j)) :
    Summable (fun p : ι × η => P p.1 p.2 * ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β)) ∧
    (∑' p : ι × η, P p.1 p.2 * ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β)) =
      (∑' p : ι × η, P p.1 p.2 * ((ε p.1 - μ) * a p.2)) - (∑' j, fdEntropy (a j)) / β := by
  obtain ⟨hSc, hSeq⟩ := weighted_columns P hP hcol (hS.div_const β)
  have heq : (fun p : ι × η => P p.1 p.2 * ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β)) =
      (fun p => P p.1 p.2 * ((ε p.1 - μ) * a p.2)) -
      (fun p => P p.1 p.2 * (fdEntropy (a p.2) / β)) := by funext p; simp only [Pi.sub_apply, mul_sub]
  rw [heq]
  refine ⟨hE.sub hSc, ?_⟩
  change (∑' p : ι × η, (P p.1 p.2 * ((ε p.1 - μ) * a p.2) -
    P p.1 p.2 * (fdEntropy (a p.2) / β))) = _
  rw [hE.tsum_sub hSc, hSeq, tsum_div_const]
end ThermalCrystals.Uniqueness
