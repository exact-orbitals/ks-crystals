module

public import ThermalCrystals.Ground.FormMultiplier

/-! # Products of tests with coefficients

Two form vectors live on a set of configurations where each of a family of coefficients is a
constant times a symmetric multiplier with bounded gradient. Then all products of these vectors with
finitely many coefficients are form vectors that live on the same set, with bounds that depend only
on the constant and on the number of factors (`GroundCell.exists_test_family`). -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open Interacting SmoothMultiplier

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {hN : M.q * l ^ 3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {X Y : Cell} {δ shift : ℝ}

/-- One coefficient acts on the vectors that live on `S`. -/
theorem exists_next_coefficient (Q : Γ.NormingExteriorForm hN gr X Y δ shift)
    {S : Set (TwoColumnIndex n)} {coef : TwoColumnIndex n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (mult : ∃ (γ : Rep n) (G : FirstDerivatives (Λ.supercell l hl) γ), (∀ q, |γ q| ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin n)) q, γ (q ∘ π) = γ q) ∧ (∀ q, ∑ i, ∑ j, (G.d i j q) ^ 2 ≤ C) ∧
      ∀ p ∈ S, coef p = C * γ p.2.2.2) :
    ∃ op : Q.Carrier → Q.Carrier, (∀ u, ‖op u‖ ≤ C * (2 + C) * ‖u‖) ∧
      ∀ u, (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation u p ≠ 0 → p ∈ S) →
        Q.evaluation (op u) =ᵐ[twoTagColumnMeasure (Λ.supercell l hl) n]
          fun p => (coef p : ℂ) * Q.evaluation u p := by
  obtain ⟨γ, G, range, sym, cost, eq⟩ := mult
  obtain ⟨N, value, bound, -⟩ := exists_formMultiplier Q G range sym hC cost
  refine ⟨fun u => (C : ℂ) • N u, fun u => ?_, fun u live => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC, mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by positivity)).2 hC
    refine (bound u).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · have split : Q.evaluation ((C : ℂ) • N u) =
        (C : ℂ) • twoHoleColumnMult (Λ.supercell l hl) γ (Q.evaluation u) := by
      rw [map_smul, value]
    rw [split]
    filter_upwards [Lp.coeFn_smul (C : ℂ) (twoHoleColumnMult (Λ.supercell l hl) γ (Q.evaluation u)),
      twoHoleColumnMult_ae γ (Q.evaluation u), live] with p h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
    by_cases h : Q.evaluation u p = 0
    · simp [h]
    · rw [eq p (h₃ h)]
      push_cast
      ring

/-- **The family of tests.** -/
theorem exists_test_family (Q : Γ.NormingExteriorForm hN gr X Y δ shift)
    {S : Set (TwoColumnIndex n)} {ι : Type} (ok : ι → Prop) (coef : ι → TwoColumnIndex n → ℝ) {C B : ℝ}
    (hC : 0 ≤ C) (mult : ∀ t, ok t → ∃ (γ : Rep n) (G : FirstDerivatives (Λ.supercell l hl) γ),
      (∀ q, |γ q| ≤ 1) ∧ (∀ (π : Equiv.Perm (Fin n)) q, γ (q ∘ π) = γ q) ∧
      (∀ q, ∑ i, ∑ j, (G.d i j q) ^ 2 ≤ C) ∧ ∀ p ∈ S, coef t p = C * γ p.2.2.2)
    (z : Bool → Q.Carrier) (size : ∀ e, ‖z e‖ ≤ B)
    (live : ∀ e, ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation (z e) p ≠ 0 → p ∈ S) :
    ∃ test : List ι × Bool → Q.Carrier, (∀ e, test ([], e) = z e) ∧
      (∀ τ, ‖test τ‖ ≤ (C * (2 + C)) ^ τ.1.length * B) ∧
      (∀ τ, ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation (test τ) p ≠ 0 → p ∈ S) ∧
      ∀ t w e, ok t → Q.evaluation (test (t :: w, e)) =ᵐ[twoTagColumnMeasure (Λ.supercell l hl) n]
        fun p => (coef t p : ℂ) * Q.evaluation (test (w, e)) p := by
  classical
  have step (t : ι) : ∃ op : Q.Carrier → Q.Carrier, (∀ u, ‖op u‖ ≤ C * (2 + C) * ‖u‖) ∧
      ∀ u, (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation u p ≠ 0 → p ∈ S) →
        (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation (op u) p ≠ 0 → p ∈ S) ∧
        (ok t → Q.evaluation (op u) =ᵐ[twoTagColumnMeasure (Λ.supercell l hl) n]
          fun p => (coef t p : ℂ) * Q.evaluation u p) := by
    by_cases h : ok t
    · obtain ⟨op, bound, value⟩ := exists_next_coefficient Q hC (mult t h)
      refine ⟨op, bound, fun u hu => ⟨?_, fun _ => value u hu⟩⟩
      filter_upwards [value u hu, hu] with p h₁ h₂ nz
      exact h₂ fun zero => nz (by rw [h₁, zero, mul_zero])
    · refine ⟨fun _ => 0, fun u => ?_, fun u _ => ⟨?_, fun h' => absurd h' h⟩⟩
      · rw [norm_zero]
        positivity
      · rw [map_zero]
        filter_upwards [Lp.coeFn_zero ℂ 2 (twoTagColumnMeasure (Λ.supercell l hl) n)] with p hp nz
        exact absurd hp nz
  choose op bound act using step
  have inside : ∀ (w : List ι) e, ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n,
      Q.evaluation (w.foldr op (z e)) p ≠ 0 → p ∈ S := by
    intro w e
    induction w with
    | nil => exact live e
    | cons t w ih => exact (act t _ ih).1
  refine ⟨fun τ => τ.1.foldr op (z τ.2), fun _ => rfl, fun ⟨w, e⟩ => ?_, fun τ => inside τ.1 τ.2,
    fun t w e h => (act t _ (inside w e)).2 h⟩
  induction w with
  | nil => simpa using size e
  | cons t w ih =>
    refine (bound t _).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    simp only [List.length_cons]
    ring

end ThermalCrystals.Ground.GroundCell
