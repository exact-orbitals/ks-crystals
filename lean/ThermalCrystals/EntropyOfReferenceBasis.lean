module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic

/-! # Entropy and mean surprisal in a reference basis

The entropy of a probability distribution `q` is at most the mean of `-log w` for a reference
distribution `w`, measured in another basis. The reference may vanish where `q` has no overlap. -/

@[expose] public noncomputable section
open Set
open scoped ENNReal
namespace ThermalCrystals.Interacting

private theorem entropy_tangent {p g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) :
    Real.negMulLog p + p ≤ (-Real.log g)*p + g := by
  rcases hp.eq_or_lt with rfl|h
  · simp [hg.le]
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hg h)) h.le
  rw [Real.log_div hg.ne' h.ne'] at hh
  have eqn : p*(g/p)=g := by field_simp
  simp only [Real.negMulLog_def]
  nlinarith [eqn]

/-- The entropy is at most the mean of `-log w` in the distribution measured in the reference
basis. The total weight of the reference may be less than one after compression. -/
theorem compressed_reference_entropy {I J : Type*} (q : I → ℝ) (w : J → ℝ)
    (A : I → J → ℝ≥0∞) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (hw : ∀ j, w j ∈ Icc (0:ℝ) 1)
    (mass : ∑' i, ENNReal.ofReal (q i)=1)
    (row : ∀ i, 0<q i → ∑' j, A i j=1) (capacity : (∑' j, (∑' i, A i j)*ENNReal.ofReal (w j))≤1)
    (ker : ∀ i j, w j=0 → q i=0 ∨ A i j=0) :
    (∑' i, ENNReal.ofReal (Real.negMulLog (q i))) ≤
      ∑' j, ∑' i, A i j*(ENNReal.ofReal (q i)*ENNReal.ofReal (-Real.log (w j))) := by
  let Q := fun i => ENNReal.ofReal (q i)
  let E := fun i => ENNReal.ofReal (Real.negMulLog (q i))
  let C := fun j => ENNReal.ofReal (-Real.log (w j))
  let W := fun j => ENNReal.ofReal (w j)
  have hc j : 0 ≤ -Real.log (w j) := neg_nonneg.mpr (Real.log_nonpos (hw j).1 (hw j).2)
  have localBound i j : A i j*(E i+Q i) ≤ A i j*(Q i*C j+W j) := by
    by_cases hz : w j=0
    · rcases ker i j hz with zero|zero <;> simp [E,Q,W,hz,zero]
    apply mul_le_mul_of_nonneg_left _ zero_le
    simp only [E,Q,C,W,← ENNReal.ofReal_add (Real.negMulLog_nonneg (hq i).1 (hq i).2) (hq i).1,
      ← ENNReal.ofReal_mul (hq i).1,← ENNReal.ofReal_add (mul_nonneg (hq i).1 (hc j)) (hw j).1]
    simpa [mul_comm] using ENNReal.ofReal_le_ofReal (entropy_tangent (hq i).1 ((hw j).1.lt_of_ne' hz))
  have left i : ∑' j, A i j*(E i+Q i) = E i+Q i := by
    rw [ENNReal.tsum_mul_right]
    by_cases hi : 0<q i
    · rw [row i hi,one_mul]
    · have z := le_antisymm (le_of_not_gt hi) (hq i).1
      simp [E,Q,z]
  have swap := tsum_le_tsum (fun i => tsum_le_tsum (localBound i))
  rw [tsum_congr left,tsum_add,mass,tsum_comm] at swap
  have decomp j : (∑' i, A i j*(Q i*C j+W j)) =
      (∑' i, A i j*(Q i*C j)) + (∑' i, A i j)*W j := by
    simp_rw [mul_add,tsum_add,ENNReal.tsum_mul_right]
  rw [tsum_congr decomp,tsum_add] at swap
  exact ENNReal.le_of_add_le_add_right (by simp : (1:ℝ≥0∞) ≠ ⊤) (swap.trans (add_le_add le_rfl capacity))

/-- The case of a normalized reference and a doubly stochastic overlap matrix. -/
theorem measured_reference_entropy {I J : Type*} (q : I → ℝ) (w : J → ℝ)
    (A : I → J → ℝ≥0∞) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (hw : ∀ j, w j ∈ Icc (0:ℝ) 1)
    (mass : ∑' i, ENNReal.ofReal (q i)=1) (ref : ∑' j, ENNReal.ofReal (w j)=1)
    (row : ∀ i, 0<q i → ∑' j, A i j=1) (col : ∀ j, ∑' i, A i j=1)
    (ker : ∀ i j, w j=0 → q i=0 ∨ A i j=0) :
    (∑' i, ENNReal.ofReal (Real.negMulLog (q i))) ≤
      ∑' j, ∑' i, A i j*(ENNReal.ofReal (q i)*ENNReal.ofReal (-Real.log (w j))) := by
  apply compressed_reference_entropy q w A hq hw mass row _ ker
  simp only [col,one_mul,ref,le_refl]

end ThermalCrystals.Interacting
