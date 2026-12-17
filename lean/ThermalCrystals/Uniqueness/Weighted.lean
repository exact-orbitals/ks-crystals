import ThermalCrystals.Uniqueness.Kernel
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Countable overlap-kernel Gibbs inequality. All terms of the competitor's
weighted grand potential must be genuinely summable on the product index set. -/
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

/-- Equality in the countable Gibbs inequality pairs every nonzero overlap with
the matching FD occupation; degeneracies are handled without choosing an order. -/
theorem weighted_gibbs_eq_iff {ι η : Type*} {β μ : ℝ} (hβ : 0 < β)
    (P : ι → η → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, HasSum (P i) 1)
    (ε : ι → ℝ) (a : η → ℝ) (ha : ∀ j, a j ∈ Icc 0 2)
    (hf : Summable fun i => (ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)
    (hs : Summable fun p : ι × η => P p.1 p.2 *
      ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β)) :
    (∑' i, ((ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)) =
      (∑' p : ι × η, P p.1 p.2 * ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β)) ↔
      ∀ i j, P i j ≠ 0 → a j = fd β μ (ε i) := by
  obtain ⟨hl, hleq⟩ := weighted_rows P hP hrow hf
  let R : ι × η → ℝ := fun p => P p.1 p.2 *
    ((ε p.1 - μ) * a p.2 - fdEntropy (a p.2) / β)
  let F : ι × η → ℝ := fun p => P p.1 p.2 *
    ((ε p.1 - μ) * fd β μ (ε p.1) - fdEntropy (fd β μ (ε p.1)) / β)
  have hg : Summable (R - F) := hs.sub hl
  have hg0 (p : ι × η) : 0 ≤ (R - F) p :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (fd_gibbs hβ (ha p.2) μ (ε p.1)) (hP p.1 p.2))
  constructor
  · intro heq i j hne
    have ht : (∑' p, (R - F) p) = 0 := by
      simp only [Pi.sub_apply, R, F]
      rw [hs.tsum_sub hl, hleq, ← heq, sub_self]
    have hz : (R - F) (i, j) = 0 := le_antisymm
      (by simpa only [ht] using hg.le_tsum (i, j) (fun p _ => hg0 p)) (hg0 _)
    have hmul : P i j * (((ε i - μ) * a j - fdEntropy (a j) / β) -
        ((ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β)) = 0 := by
      simpa only [R, F, Pi.sub_apply, ← mul_sub] using hz
    have he := (mul_eq_zero.mp hmul).resolve_left hne
    exact (fd_gibbs_eq_iff hβ (ha j) μ (ε i)).mp (sub_eq_zero.mp he).symm
  · intro h
    rw [← hleq]
    apply tsum_congr
    intro p
    by_cases hp : P p.1 p.2 = 0
    · simp only [hp, zero_mul]
    · rw [h p.1 p.2 hp]

/-- Reconstruction of the operator free-energy expression from the overlap
kernel, using its column sums for the entropy term. -/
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
