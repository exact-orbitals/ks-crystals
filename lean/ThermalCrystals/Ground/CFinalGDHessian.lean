import ThermalCrystals.Ground.CFinalGDGradient

/-!
# From the norming vectors back to the leading traces

`twoHoleNormingVector … k b i = Σ_j (H_L)_{ij} • twoHoleLeadingTrace … k b j` and
`twoHoleLeadingTrace … k b j = Σ_a gradCoeff k a b j • V_{k+1}^a(0)`. Given a real left inverse
`N` of the pair Hessian (an input: no producer of a uniform bound on `H_L⁻¹` exists) and the left inverse `L` of the gradient coefficients
(`theoremJ_gradCoeff_leftInverse`), every `V_{k+1}^a(0)` is a fixed combination of the norming
vectors, and so is its image under any continuous linear map (a mask).

* `twoHoleLeadingTrace_eq_sum_normingVector`;
* `twoHoleSecondTrace_zero_eq_sum_normingVector`;
* `norm_map_twoHoleSecondTrace_zero_le`: `‖T V_{k+1}^a(0)‖ ≤ Σ_j Σ_b |L| Σ_i |N| ‖T w_i^b‖`;
-/

noncomputable section

open Filter

namespace ThermalCrystals.Ground

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Hessian inversion.** -/
theorem twoHoleLeadingTrace_eq_sum_normingVector (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (Z ζ δ : ℝ)
    (k : ℕ) (b : Fin (2 * k + 1)) (N : Fin 3 → Fin 3 → ℝ)
    (hNinv : ∀ j j', ∑ i, N j i * E.twoHolePairHessian g c R i j' = if j = j' then 1 else 0)
    (j : Fin 3) :
    E.twoHoleLeadingTrace hN c R Z ζ δ k b j =
      ∑ i, ((N j i : ℝ) : ℂ) • E.twoHoleNormingVector hN g c R Z ζ δ k b i := by
  simp only [twoHoleNormingVector, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hc : ∀ j', ∑ i, ((N j i : ℝ) : ℂ) * ((E.twoHolePairHessian g c R i j' : ℝ) : ℂ) =
      if j = j' then 1 else 0 := by
    intro j'
    have := congrArg (fun r : ℝ => (r : ℂ)) (hNinv j j')
    push_cast at this
    rw [this]; split_ifs <;> simp
  simp only [← Finset.sum_smul, hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The leading second traces as combinations of the norming vectors.** -/
theorem twoHoleSecondTrace_zero_eq_sum_normingVector (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (Z ζ δ : ℝ)
    (k : ℕ) (N : Fin 3 → Fin 3 → ℝ)
    (hNinv : ∀ j j', ∑ i, N j i * E.twoHolePairHessian g c R i j' = if j = j' then 1 else 0)
    (L : Fin (2 * (k + 1) + 1) → Fin 3 → Fin (2 * k + 1) → ℝ)
    (hL : ∀ a a', ∑ j, ∑ b, L a' j b * theoremJ_gradCoeff k a b j = if a = a' then 1 else 0)
    (a' : Fin (2 * (k + 1) + 1)) :
    E.twoHoleSecondTrace hN c R Z ζ δ (k + 1) a' 0 =
      ∑ j, ∑ b, ((L a' j b : ℝ) : ℂ) •
        ∑ i, ((N j i : ℝ) : ℂ) • E.twoHoleNormingVector hN g c R Z ζ δ k b i := by
  rw [eq_sum_gradCoeff_leftInverse k L hL (fun a => E.twoHoleSecondTrace hN c R Z ζ δ (k + 1) a 0) a']
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← E.twoHoleLeadingTrace_eq_sum_normingVector hN g c R Z ζ δ k b N hNinv j]
  rfl

/-- **Norm bound through any continuous linear map.** -/
theorem norm_map_twoHoleSecondTrace_zero_le (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (Z ζ δ : ℝ)
    (k : ℕ) (N : Fin 3 → Fin 3 → ℝ)
    (hNinv : ∀ j j', ∑ i, N j i * E.twoHolePairHessian g c R i j' = if j = j' then 1 else 0)
    (L : Fin (2 * (k + 1) + 1) → Fin 3 → Fin (2 * k + 1) → ℝ)
    (hL : ∀ a a', ∑ j, ∑ b, L a' j b * theoremJ_gradCoeff k a b j = if a = a' then 1 else 0)
    (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (a' : Fin (2 * (k + 1) + 1)) :
    ‖T (E.twoHoleSecondTrace hN c R Z ζ δ (k + 1) a' 0)‖ ≤
      ∑ j, ∑ b, |L a' j b| *
        ∑ i, |N j i| * ‖T (E.twoHoleNormingVector hN g c R Z ζ δ k b i)‖ := by
  rw [E.twoHoleSecondTrace_zero_eq_sum_normingVector hN g c R Z ζ δ k N hNinv L hL a']
  simp only [map_sum, map_smul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

end GroundCell

end ThermalCrystals.Ground
