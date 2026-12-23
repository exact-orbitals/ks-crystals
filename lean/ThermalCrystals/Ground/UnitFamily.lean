module

public import Mathlib

/-!
# Pointwise estimates for a field of unit vectors

`U` is a unit vector, `Ψ i` its first derivatives and `Ξ i j` its second derivatives, in a real
inner product space. The constraint `‖U‖ = 1` gives `⟪U, Ψ i⟫ = 0` and
`⟪U, Ξ i j⟫ = -⟪Ψ i, Ψ j⟫`. The Gram matrix of the first derivatives has trace
`s = ∑ ‖Ψ i‖²` and squared norm at least `s²/3`, which bounds `‖Ξ‖²` from below.
-/

@[expose] public section

open scoped RealInnerProductSpace
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U W : H} {Ψ : Fin 3 → H} {Ξ : Fin 3 → Fin 3 → H}

/-- The second derivatives of a unit vector field control the gradient of its modulus
`a² = δ² + ∑ ‖Ψ i‖²` and, through the Gram matrix, a quartic term. -/
theorem unit_hessian_lower (hU : ‖U‖ = 1) (h₁ : ∀ i, ⟪U, Ψ i⟫ = 0)
    (h₂ : ∀ i j, ⟪U, Ξ i j⟫ = -⟪Ψ i, Ψ j⟫) {a : ℝ} (ha : 0 < a) (hs : ∑ i, ‖Ψ i‖ ^ 2 ≤ a ^ 2)
    {g : Fin 3 → ℝ} (hg : ∀ j, a * g j = ∑ i, ⟪Ψ i, Ξ i j⟫) :
    ∑ j, g j ^ 2 + (∑ i, ‖Ψ i‖ ^ 2) ^ 2 / 3 ≤ ∑ i, ∑ j, ‖Ξ i j‖ ^ 2 := by
  let P (i j : Fin 3) : H := Ξ i j - ⟪U, Ξ i j⟫ • U
  have hP (i j) : ‖P i j‖ ^ 2 + ⟪Ψ i, Ψ j⟫ ^ 2 = ‖Ξ i j‖ ^ 2 := by
    have h : ⟪P i j, ⟪U, Ξ i j⟫ • U⟫ = 0 := by
      rw [inner_smul_right, real_inner_comm U (P i j)]
      simp only [P, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hU]
      ring
    have hn := norm_add_sq_real (P i j) (⟪U, Ξ i j⟫ • U)
    rw [h, norm_smul, hU, h₂] at hn
    simp only [P, ← h₂, sub_add_cancel] at hn ⊢
    rw [hn, ← neg_sq ⟪Ψ i, Ψ j⟫, ← h₂, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hg' (j) : g j ^ 2 ≤ ∑ i, ‖P i j‖ ^ 2 := by
    have he : a * g j = ∑ i, ⟪Ψ i, P i j⟫ := by
      rw [hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [P, inner_sub_right, inner_smul_right, real_inner_comm U, h₁, mul_zero, sub_zero]
    have hc : (a * g j) ^ 2 ≤ (∑ i, ‖Ψ i‖ ^ 2) * ∑ i, ‖P i j‖ ^ 2 := by
      rw [he]
      refine (sq_le_sq' ?_ ?_).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      · rw [neg_le, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun i _ => (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      · exact Finset.sum_le_sum fun i _ => real_inner_le_norm _ _
    have h0 : 0 ≤ ∑ i, ‖P i j‖ ^ 2 := by positivity
    have := hc.trans (mul_le_mul_of_nonneg_right hs h0)
    rw [mul_pow] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hG : (∑ i, ‖Ψ i‖ ^ 2) ^ 2 / 3 ≤ ∑ i, ∑ j, ⟪Ψ i, Ψ j⟫ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖Ψ i‖ ^ 2)
    have hd : ∑ i, (‖Ψ i‖ ^ 2) ^ 2 ≤ ∑ i, ∑ j, ⟪Ψ i, Ψ j⟫ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← real_inner_self_eq_norm_sq]
      exact Finset.single_le_sum (f := fun j => ⟪Ψ i, Ψ j⟫ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
    linarith
  calc _ ≤ (∑ j, ∑ i, ‖P i j‖ ^ 2) + ∑ i, ∑ j, ⟪Ψ i, Ψ j⟫ ^ 2 :=
        add_le_add (Finset.sum_le_sum fun j _ => hg' j) hG
    _ = _ := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => hP i j

/-- The Laplacian `2 w U - 2 W - 2 ∑ ρ i • Ψ i` of a unit vector field: its component along `U`
determines `w`, and its norm is `s²` up to a remainder orthogonal to `U`. -/
theorem unit_laplacian (hU : ‖U‖ = 1) (h₁ : ∀ i, ⟪U, Ψ i⟫ = 0)
    (h₂ : ∀ i j, ⟪U, Ξ i j⟫ = -⟪Ψ i, Ψ j⟫) {w : ℝ} {ρ : Fin 3 → ℝ}
    (hL : ∑ i, Ξ i i = (2 * w) • U - (2 : ℝ) • W - (2 : ℝ) • ∑ i, ρ i • Ψ i) :
    2 * w = 2 * ⟪U, W⟫ - ∑ i, ‖Ψ i‖ ^ 2 ∧
    ‖∑ i, Ξ i i‖ ^ 2 ≤ (∑ i, ‖Ψ i‖ ^ 2) ^ 2 + 8 * ‖W‖ ^ 2 +
      8 * ((∑ i, ρ i ^ 2) * ∑ i, ‖Ψ i‖ ^ 2) := by
  set s := ∑ i, ‖Ψ i‖ ^ 2
  set Z := ∑ i, ρ i • Ψ i
  have hZ : ⟪U, Z⟫ = 0 := by
    simp only [Z, inner_sum, inner_smul_right, h₁, mul_zero, Finset.sum_const_zero]
  have hT : ⟪U, ∑ i, Ξ i i⟫ = -s := by
    simp only [s, inner_sum, h₂, real_inner_self_eq_norm_sq, Finset.sum_neg_distrib]
  have hw : 2 * w = 2 * ⟪U, W⟫ - s := by
    rw [hL] at hT
    simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hU, hZ] at hT
    linarith
  refine ⟨hw, ?_⟩
  have hZn : ‖Z‖ ^ 2 ≤ (∑ i, ρ i ^ 2) * s := by
    have h : ‖Z‖ ≤ ∑ i, |ρ i| * ‖Ψ i‖ := (norm_sum_le _ _).trans_eq (by simp [norm_smul])
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |ρ i|)
      fun i => ‖Ψ i‖
  let R : H := (2 * ⟪U, W⟫) • U - (2 : ℝ) • W - (2 : ℝ) • Z
  have hR : ∑ i, Ξ i i = (-s) • U + R := by
    rw [hL, hw]
    simp only [R]
    module
  have hUR : ⟪(-s) • U, R⟫ = 0 := by
    simp only [R, inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hU, hZ, conj_trivial]
    ring
  have hV : ‖⟪U, W⟫ • U - W‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hU, inner_smul_left, conj_trivial, mul_one, Real.norm_eq_abs,
      sq_abs]
    nlinarith [sq_nonneg ⟪U, W⟫]
  have hRn : ‖R‖ ^ 2 ≤ 8 * ‖W‖ ^ 2 + 8 * ((∑ i, ρ i ^ 2) * s) := by
    have he : R = (2 : ℝ) • ((⟪U, W⟫ • U - W) - Z) := by
      simp only [R]
      module
    have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (⟪U, W⟫ • U - W) Z) 2
    rw [he, norm_smul, mul_pow, Real.norm_ofNat]
    nlinarith [sq_nonneg (‖⟪U, W⟫ • U - W‖ - ‖Z‖)]
  rw [hR, norm_add_sq_real, hUR, norm_smul, hU, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
  linarith

end ThermalCrystals.Ground
