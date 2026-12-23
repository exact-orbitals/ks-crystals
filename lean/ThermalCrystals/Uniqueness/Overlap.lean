module

public import ThermalCrystals.H1Basics
public import ThermalCrystals.HilbertBasisSums

/-! The squared inner products of the members of two Hilbert bases form a doubly stochastic
kernel. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The squared inner product of a member of `b` and a member of `c`. -/
def overlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H)
    (i : ι) (j : η) : ℝ := ‖inner ℂ (b i) (c j)‖ ^ 2

theorem overlap_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) (i : ι) (j : η) :
    0 ≤ overlap b c i j := sq_nonneg _

theorem overlap_column {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) (j : η) :
    HasSum (fun i => overlap b c i j) 1 := by
  simpa [overlap, c.orthonormal.norm_eq_one j] using hasSum_norm_inner_sq b (c j)

theorem overlap_row {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) (i : ι) :
    HasSum (fun j => overlap b c i j) 1 := by
  have hh := hasSum_norm_inner_sq c (b i)
  have he : (fun j => ‖inner ℂ (c j) (b i)‖ ^ 2) = fun j => overlap b c i j := by
    funext j
    rw [overlap, norm_inner_symm]
  rw [he, b.orthonormal.norm_eq_one i, one_pow] at hh
  exact hh

end ThermalCrystals.Uniqueness
