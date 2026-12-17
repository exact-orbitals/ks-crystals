import ThermalCrystals.H1Basics
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Parseval in the nonnegative real form needed by the overlap weights. -/
theorem hasSum_sq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert h using 1
  · funext i
    simp only [Complex.reCLM_apply]
    rw [← inner_conj_symm x (b i), Complex.conj_mul']
    norm_cast
  · simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast

/-- Squared overlaps of two complete orthonormal bases. -/
def overlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H)
    (i : ι) (j : η) : ℝ := ‖inner ℂ (b i) (c j)‖ ^ 2

theorem overlap_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) (i : ι) (j : η) :
    0 ≤ overlap b c i j := sq_nonneg _

theorem overlap_column {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) (j : η) :
    HasSum (fun i => overlap b c i j) 1 := by
  simpa [overlap, c.orthonormal.norm_eq_one j] using hasSum_sq_inner b (c j)

theorem overlap_row {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι η : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) (i : ι) :
    HasSum (fun j => overlap b c i j) 1 := by
  have hh := hasSum_sq_inner c (b i)
  have he : (fun j => ‖inner ℂ (c j) (b i)‖ ^ 2) = fun j => overlap b c i j := by
    funext j
    rw [overlap, norm_inner_symm]
  rw [he, b.orthonormal.norm_eq_one i, one_pow] at hh
  exact hh

/-- Same-basis probe: squared overlaps are exactly the identity kernel. -/
theorem overlap_probe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι ℂ H) (i j : ι) :
    overlap b b i j = if i = j then 1 else 0 := by
  rw [overlap, orthonormal_iff_ite.mp b.orthonormal i j]
  split_ifs <;> norm_num
end ThermalCrystals.Uniqueness
