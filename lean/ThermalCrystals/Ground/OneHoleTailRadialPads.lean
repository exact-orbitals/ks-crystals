module

public import ThermalCrystals.Ground.ConormalFlexibleCutoff
public import ThermalCrystals.Ground.TwoHoleTailPads

/-! # Nested radial cutoffs for the one-hole masked tail

The innermost energy cutoff is the square of the cutoff in the
statement, since that cutoff occurs in both its input and output.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace ThermalCrystals.Ground

open ColumnRegularity ColumnRegularity.ConormalInteriorStep
open GroundCell

/-- Nested radial cutoffs with a prescribed squared innermost cutoff. -/
theorem exists_oneHoleTail_radial_pads {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ (r₀ : ℝ) (χ : ℝ → ℝ) (γ : ℕ → ℝ → ℝ) (rad : ℕ → ℝ) (c₀ : ℝ),
      0 < r₀ ∧ 2 * r₀ < t ∧ 0 ≤ c₀ ∧
      ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) ∧ HasCompactSupport (fun x : Phys => χ ‖x‖) ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ r₀, χ r = 1) ∧
      (∀ r, 2 * r₀ ≤ r → χ r = 0) ∧ γ 0 = (fun r => χ r * χ r) ∧
      (∀ j, 0 ≤ rad j) ∧ (∀ j ≤ N + 1, rad j < t) ∧
      (∀ j, ContDiff ℝ ∞ (fun x : Phys => γ j ‖x‖)) ∧
      (∀ j, HasCompactSupport (fun x : Phys => γ j ‖x‖)) ∧
      (∀ j, ∀ r > rad j, γ j r = 0) ∧ (∀ j, ∀ r > 0, DifferentiableAt ℝ (γ j) r) ∧
      (∀ j, Measurable (γ j)) ∧ (∀ j r, 0 ≤ γ j r ∧ γ j r ≤ 1) ∧
      (∀ j r, |γ j r| ≤ γ (j+1) r) ∧
      (∀ j ≤ N, ∀ x i, |fderiv ℝ (fun y : Phys => γ j ‖y‖) x
        (EuclideanSpace.single i 1)| ≤ c₀ * γ (j+1) ‖x‖) := by
  let base := t / (2 * ((N : ℝ) + 3))
  have hden : 0 < 2 * ((N : ℝ) + 3) := by positivity
  have hbase : 0 < base := div_pos ht hden
  let lower (j : ℕ) := (2 * (j : ℝ) + 1) * base
  let upper (j : ℕ) := (2 * (j : ℝ) + 2) * base
  let f (j : ℕ) := variableRadialCut (lower j) (upper j)
  let γ (j : ℕ) (r : ℝ) := if j = 0 then f j r * f j r else f j r
  have hl (j : ℕ) : 0 < lower j := by
    dsimp only [lower]
    positivity
  have hlu (j : ℕ) : lower j < upper j := by dsimp only [lower, upper]; linarith
  have hul (j : ℕ) : upper j < lower (j+1) := by
    dsimp only [lower, upper]
    push_cast
    nlinarith only [hbase]
  have hr (j : ℕ) (hj : j ≤ N + 1) : upper j < t := by
    have hj' : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hj
    dsimp only [upper, base]
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_right hj' ht.le, ht]
  have hf (j : ℕ) (r : ℝ) : 0 ≤ f j r ∧ f j r ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₁ (j : ℕ) {r : ℝ} (h : r ≤ lower j) : f j r = 1 :=
    variableRadialCut_core (hlu j) h
  have h₀ (j : ℕ) {r : ℝ} (h : upper j ≤ r) : f j r = 0 :=
    variableRadialCut_outer (hlu j) h
  have eq (j : ℕ) :
      (fun x : Phys => f j ‖x‖) = Interior.radialCutoff 0 (lower j) (upper j) := by
    funext x
    simp only [f, variableRadialCut, Interior.radialCutoff, dist_zero_right, add_comm (lower j)]
  have fs (j : ℕ) : ContDiff ℝ ∞ (fun x : Phys => f j ‖x‖) := by
    rw [eq]
    exact (Interior.radialCutoff_spec 0 (hl j) (hlu j)).1.1
  have fc (j : ℕ) : HasCompactSupport (fun x : Phys => f j ‖x‖) := by
    rw [eq]
    exact (Interior.radialCutoff_spec 0 (hl j) (hlu j)).1.2.1
  have fall (j : ℕ) : ContDiff ℝ ∞ (f j) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have gs (j : ℕ) : ContDiff ℝ ∞ (fun x : Phys => γ j ‖x‖) := by
    by_cases h : j = 0
    · simpa only [γ, h, ite_true] using (fs j).mul (fs j)
    · simpa only [γ, h, ite_false] using fs j
  have gc (j : ℕ) : HasCompactSupport (fun x : Phys => γ j ‖x‖) := by
    by_cases h : j = 0
    · subst j
      change HasCompactSupport (fun x : Phys => f 0 ‖x‖ * f 0 ‖x‖)
      apply (fc 0).of_isClosed_subset (isClosed_tsupport _)
      apply closure_mono
      intro x hx hzero
      exact hx (mul_eq_zero.mpr (Or.inl hzero))
    · simpa only [γ, h, ite_false] using fc j
  have ga (j : ℕ) : ContDiff ℝ ∞ (γ j) := by
    by_cases h : j = 0
    · simpa only [γ, h, ite_true] using (fall j).mul (fall j)
    · simpa only [γ, h, ite_false] using fall j
  have gp (j : ℕ) (r : ℝ) : 0 ≤ γ j r ∧ γ j r ≤ 1 := by
    by_cases h : j = 0
    · subst j
      simp only [γ, ite_true]
      refine ⟨mul_nonneg (hf 0 r).1 (hf 0 r).1, ?_⟩
      simpa only [one_mul] using
        mul_le_mul (hf 0 r).2 (hf 0 r).2 (hf 0 r).1 zero_le_one
    · simpa only [γ, h, ite_false] using hf j r
  have gn (j : ℕ) (r : ℝ) : γ (j+1) r * γ j r = γ j r := by
    by_cases h : upper j ≤ r
    · simp [γ, h₀ j h]
    · have he := h₁ (j+1) ((lt_of_not_ge h).trans (hul j)).le
      simp [γ, he]
  choose C hC bound using fun j => cutoffPartial_le_of_nested (gs j) (gc j)
    (gs (j+1)).continuous (fun y => gn j ‖y‖)
  let B := ∑ j ∈ Finset.range (N+1), C j
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => hC _
  refine ⟨base, f 0, γ, upper, B, hbase, ?_, hB, fs 0, fc 0, hf 0, ?_, ?_, ?_,
    fun j => (hl j).le.trans (hlu j).le, hr, gs, gc, ?_, ?_, fun j => (ga j).continuous.measurable,
    gp, ?_, ?_⟩
  · simpa [upper] using hr 0 (by omega)
  · exact fun r h => h₁ 0 (by simpa [lower] using h)
  · exact fun r h => h₀ 0 (by simpa [upper] using h)
  · exact funext fun r => by rfl
  · intro j r h
    simp [γ, h₀ j h.le]
  · exact fun j r _ => (ga j).differentiable (by simp) r
  · intro j r
    rw [abs_of_nonneg (gp j r).1, ← gn j r]
    exact (mul_le_mul_of_nonneg_left (gp j r).2 (gp (j+1) r).1).trans_eq (mul_one _)
  · intro j hj x i
    have h := bound j i x
    rw [abs_of_nonneg (gp (j+1) ‖x‖).1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C)
      (fun i _ => hC i) (Finset.mem_range.mpr (by omega))) (gp (j+1) ‖x‖).1)

end ThermalCrystals.Ground
