import ThermalCrystals.SharedTaggedHessianTransfer

/-! Finite input-energy truncation of the true Gibbs transfer estimate. The
canonical reverse heat error is controlled in the full state. This permits
Hessian absorption before any summability of the full tagged graph is known. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "H" => SpaceSpinL2 S (M.q*l^3)

theorem GibbsCell.tagged_transfer_partial_coefficients (B : GibbsCell M β l hl) (A : H →L[ℂ] H)
    (J : Finset ℕ) (R : ℕ → H) {lam : ℝ} (hlam : 0 < lam)
    (preserve : ∀ j ∈ J, A (B.ψ j) ∈ B.trace.space S)
    (overlap : ∀ i j, j ∈ J → ((B.levels.energy i-B.levels.energy j+lam : ℝ):ℂ) *
      inner ℂ (B.ψ i) (A (B.ψ j)) = inner ℂ (B.ψ i) (R j)) :
    lam^2 * (∑ j ∈ J, canonicalGibbs B.levels j * ‖A (B.ψ j)‖^2) ≤
      2*(∑ j ∈ J, canonicalGibbs B.levels j * ‖R j‖^2) +
        (2*(∑' j, canonicalGibbs B.levels j * ‖A.adjoint (B.ψ j)‖^2)/(Real.exp 1*β)) *
          lam * Real.exp (-β*lam/4) := by
  classical
  let U := Submodule.span ℂ (B.ψ '' (J : Set ℕ))
  let : FiniteDimensional ℂ U := Module.Finite.span_of_finite _ (J.finite_toSet.image _)
  let P := U.starProjection
  have cut (j) : P (B.ψ j) = if j ∈ J then B.ψ j else 0 := by
    by_cases h : j ∈ J
    · rw [ite_eq_left h]
      exact U.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨j,h,rfl⟩)
    · rw [ite_eq_right h]
      apply (Submodule.starProjection_apply_eq_zero_iff U).mpr
      rw [Submodule.mem_orthogonal']
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i,hi,rfl⟩ := hy
        exact B.ortho.2 (fun e => h (e ▸ hi))
      | zero => simp
      | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
      | smul c x _ hx => simp [inner_smul_right,hx]
  let W := A.comp P
  let r j := if j ∈ J then R j else 0
  have wcut (j) : W (B.ψ j) = if j ∈ J then A (B.ψ j) else 0 := by
    change A (P _) = _
    rw [cut]
    split <;> simp
  have preserve' (j) : W (B.ψ j) ∈ B.trace.space S := by rw [wcut]; split_ifs with hj; exact preserve j hj; exact Submodule.zero_mem _
  have e' (i j) : ((B.levels.energy i-B.levels.energy j+lam : ℝ):ℂ) *
      inner ℂ (B.ψ i) (W (B.ψ j)) = inner ℂ (B.ψ i) (r j) := by
    by_cases hj : j ∈ J
    · simpa only [wcut,ite_eq_left hj,r] using overlap i j hj
    · simp [wcut,hj,r]
  let p := canonicalGibbs B.levels
  have rs : HasSum (fun j => p j * ‖r j‖^2) (∑ j ∈ J,p j * ‖R j‖^2) := by
    have h : HasSum (fun j => p j * ‖r j‖^2) (∑ j ∈ J, p j * ‖r j‖^2) := hasSum_sum_of_ne_finset_zero (s:=J) (f:=fun j => p j * ‖r j‖^2) (fun j hj => by simp [r,hj])
    have he := Finset.sum_congr (s₁:=J) rfl (f:=fun j => p j * ‖r j‖^2) (g:=fun j => p j * ‖R j‖^2) (fun j hj => by simp [r,hj])
    exact he ▸ h
  have asum : (∑' j,p j*‖W (B.ψ j)‖^2) = ∑ j ∈ J,p j*‖A (B.ψ j)‖^2 := by
    rw [tsum_eq_sum (s:=J) (fun j hj => by simp [wcut,hj])]
    exact Finset.sum_congr rfl (fun j hj => by rw [wcut j,ite_eq_left hj])
  have h := B.tagged_transfer_coefficients W r hlam preserve' e' rs.summable
  change lam^2*(∑' j,p j*‖W (B.ψ j)‖^2) ≤ 2*(∑' j,p j*‖r j‖^2) + _ at h
  rw [asum,rs.tsum_eq] at h
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  have cap : (∑' j,p j*‖W.adjoint (B.ψ j)‖^2) ≤ ∑' j,p j*‖A.adjoint (B.ψ j)‖^2 := by
    have cost (T : H →L[ℂ] H) : Summable (fun j => p j*‖T (B.ψ j)‖^2) := by
      apply Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)) _ ((canonicalGibbs_summable B.levels).mul_right (‖T‖^2))
      intro j
      apply mul_le_mul_of_nonneg_left _ (canonicalGibbs_pos _ _).le
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [B.ortho.norm_eq_one] using T.le_opNorm (B.ψ j)) _
    apply (cost W.adjoint).tsum_le_tsum _ (cost A.adjoint)
    intro j
    have hb : ‖P.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact U.starProjection_norm_le
    change _ ≤ _
    rw [show W.adjoint = P.adjoint.comp A.adjoint from ContinuousLinearMap.adjoint_comp A P]
    apply mul_le_mul_of_nonneg_left _ (canonicalGibbs_pos _ _).le
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (P.adjoint.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _))
  exact h.trans (by gcongr)

end ThermalCrystals.PhysicalBoundary
