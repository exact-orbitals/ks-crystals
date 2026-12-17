import ThermalCrystals.OperatorLayerNormality
import ThermalCrystals.OperatorLayerSorting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ThermalCrystals.OperatorLayerEigenvalues
open DensityMatrix
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local instance eigenvalueOperatorNormedGroup : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance eigenvalueOperatorNormedSpace : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

lemma operator_quadratic_difference (γ η : DensityMatrix) (w : H) :
    |(inner ℂ w (γ.operator w)).re - (inner ℂ w (η.operator w)).re| ≤
      γ.traceDistance η * ‖w‖ ^ 2 := by
  have h := γ.traceFunctional_difference_le η (rankOne ℂ w w)
  have hr : ‖rankOne ℂ w w‖ = ‖w‖ ^ 2 := by rw [norm_rankOne]; ring
  have hre := Complex.abs_re_le_norm (γ.traceFunctional (rankOne ℂ w w) - η.traceFunctional (rankOne ℂ w w))
  rw [γ.traceFunctional_rankOne, η.traceFunctional_rankOne] at h hre
  rw [hr] at h
  rw [Complex.sub_re] at hre
  exact hre.trans h

lemma head_quadratic_upper (γ : DensityMatrix) (hn : Antitone γ.n) (j : ℕ) (w : H)
    (hw : ∀ i < j, inner ℂ (γ.vector i) w = 0) :
    (inner ℂ w (γ.operator w)).re ≤ γ.n j * ‖w‖ ^ 2 := by
  have hs : Summable (fun i => γ.n i * ‖inner ℂ (γ.vector i) w‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) _
      (γ.trace_summable.mul_right (‖w‖ ^ 2))
    intro i
    have hi : ‖inner ℂ (γ.vector i) w‖ ≤ ‖w‖ := by simpa only [γ.vector_norm, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (γ.vector i) w
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) (γ.occ_nonneg i)
  have hcoeff := γ.orthonormal_vector.inner_products_summable w
  have hB := γ.orthonormal_vector.tsum_inner_products_le w
  rw [γ.operator_quadratic]
  calc
    _ ≤ ∑' i, γ.n j * ‖inner ℂ (γ.vector i) w‖ ^ 2 := by
      apply hs.tsum_le_tsum _ (hcoeff.mul_left (γ.n j))
      intro i
      by_cases hi : i < j
      · rw [hw i hi, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hn (Nat.le_of_not_gt hi)) (sq_nonneg _)
    _ = γ.n j * ∑' i, ‖inner ℂ (γ.vector i) w‖ ^ 2 := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (γ.occ_nonneg j)

lemma norm_sq_finite_combination (η : DensityMatrix) (N : ℕ) (c : Fin N → ℂ) :
    ‖∑ i : Fin N, c i • η.vector i‖ ^ 2 = ∑ i : Fin N, ‖c i‖ ^ 2 := by
  have hon := η.orthonormal_vector.comp (fun i : Fin N => (i : ℕ)) Fin.val_injective
  have hi := hon.inner_sum c c Finset.univ
  dsimp only [Function.comp_apply] at hi
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

lemma head_quadratic_lower (η : DensityMatrix) (hn : Antitone η.n) (j : ℕ)
    (c : Fin (j + 1) → ℂ) :
    η.n j * ‖∑ i : Fin (j + 1), c i • η.vector i‖ ^ 2 ≤
      (inner ℂ (∑ i : Fin (j + 1), c i • η.vector i)
        (η.operator (∑ i : Fin (j + 1), c i • η.vector i))).re := by
  let w : H := ∑ i : Fin (j + 1), c i • η.vector i
  have hon := η.orthonormal_vector.comp (fun i : Fin (j + 1) => (i : ℕ)) Fin.val_injective
  have hc (i : Fin (j + 1)) : inner ℂ (η.vector i) w = c i :=
    hon.inner_right_sum c (Finset.mem_univ i)
  have hs : Summable (fun i => η.n i * ‖inner ℂ (η.vector i) w‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (η.occ_nonneg i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_right (η.occ_le_two i) (sq_nonneg _))
      ((η.orthonormal_vector.inner_products_summable w).mul_left 2)
  change η.n j * ‖w‖ ^ 2 ≤ (inner ℂ w (η.operator w)).re
  rw [η.operator_quadratic]
  calc
    _ = ∑ i : Fin (j + 1), η.n j * ‖c i‖ ^ 2 := by
      rw [show ‖w‖ ^ 2 = ∑ i : Fin (j + 1), ‖c i‖ ^ 2 from norm_sq_finite_combination η _ c, Finset.mul_sum]
    _ ≤ ∑ i : Fin (j + 1), η.n i * ‖inner ℂ (η.vector i) w‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [hc]
      exact mul_le_mul_of_nonneg_right (hn (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
    _ = ∑ i ∈ Finset.range (j + 1), η.n i * ‖inner ℂ (η.vector i) w‖ ^ 2 := Fin.sum_univ_eq_sum_range (fun i => η.n i * ‖inner ℂ (η.vector i) w‖ ^ 2) (j + 1)
    _ ≤ _ := hs.sum_le_tsum _ (fun i _ => mul_nonneg (η.occ_nonneg i) (sq_nonneg _))

/-- A dimension argument supplies a nonzero vector in the first j+1 eigenspaces of η
orthogonal to the first j spectral vectors of γ. No completeness is assumed. -/
lemma exists_head_vector (γ η : DensityMatrix) (j : ℕ) :
    ∃ c : Fin (j + 1) → ℂ, (∑ i : Fin (j + 1), c i • η.vector i) ≠ 0 ∧
      ∀ i < j, inner ℂ (γ.vector i) (∑ k : Fin (j + 1), c k • η.vector k) = 0 := by
  classical
  let W : (Fin (j + 1) → ℂ) →ₗ[ℂ] H :=
    ∑ i : Fin (j + 1), (LinearMap.proj i).smulRight (η.vector i)
  have hW (c : Fin (j + 1) → ℂ) : W c = ∑ i : Fin (j + 1), c i • η.vector i := by
    simp only [W, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  let G : (Fin (j + 1) → ℂ) →ₗ[ℂ] (Fin j → ℂ) :=
    LinearMap.pi (fun i => (innerSL ℂ (γ.vector i)).toLinearMap.comp W)
  have hker : LinearMap.ker G ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp only [Module.finrank_pi, Fintype.card_fin]; omega)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, ?_, ?_⟩
  · intro hz
    apply hc0
    funext i
    have hon := η.orthonormal_vector.comp (fun i : Fin (j + 1) => (i : ℕ)) Fin.val_injective
    exact Fintype.linearIndependent_iff.mp hon.linearIndependent c hz i
  · intro i hi
    have hh := congrFun (LinearMap.mem_ker.mp hc) ⟨i, hi⟩
    simpa only [G, LinearMap.pi_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, Pi.zero_apply, hW] using hh

/-- Sorted spectral occupations are Lipschitz in the variational trace norm. -/
theorem occupation_le_add_distance (γ η : DensityMatrix) (hγ : Antitone γ.n)
    (hη : Antitone η.n) (j : ℕ) : η.n j ≤ γ.n j + γ.traceDistance η := by
  obtain ⟨c, hw0, hw⟩ := exists_head_vector γ η j
  let w : H := ∑ i : Fin (j + 1), c i • η.vector i
  have hup := head_quadratic_upper γ hγ j w hw
  have hlo := head_quadratic_lower η hη j c
  have hd := operator_quadratic_difference γ η w
  have hp : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  have hab := (le_abs_self ((inner ℂ w (η.operator w)).re - (inner ℂ w (γ.operator w)).re)).trans
    (by simpa only [abs_sub_comm] using hd)
  have hh : η.n j * ‖w‖ ^ 2 ≤ (γ.n j + γ.traceDistance η) * ‖w‖ ^ 2 := by
    dsimp only [w] at hup hab ⊢
    nlinarith
  exact (mul_le_mul_iff_left₀ hp).mp hh

/-- The sorted occupation map is 1-Lipschitz for each fixed index. -/
theorem occupation_difference_le (γ η : DensityMatrix) (hγ : Antitone γ.n)
    (hη : Antitone η.n) (j : ℕ) : |γ.n j - η.n j| ≤ γ.traceDistance η := by
  have h1 := occupation_le_add_distance γ η hγ hη j
  have h2 := occupation_le_add_distance η γ hη hγ j
  rw [traceDistance_symm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Equal operators have equal decreasing occupation lists, including zero occupations. -/
theorem sorted_occupations_eq {γ η : DensityMatrix} (hγ : Antitone γ.n)
    (hη : Antitone η.n) (hop : γ.operator = η.operator) : γ.n = η.n := by
  funext j
  have h := occupation_difference_le γ η hγ hη j
  rw [(traceDistance_zero_iff_operator_eq γ η).2 hop] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Every zero-vanishing real spectral sum is independent of the recorded orbitals and
of the order or omission of zero slots. This includes the trace entropy. -/
theorem spectral_sum_eq_of_operator_eq {γ η : DensityMatrix} (hop : γ.operator = η.operator)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (Summable (fun i => f (γ.n i)) ↔ Summable (fun i => f (η.n i))) ∧
      (∑' i, f (γ.n i)) = ∑' i, f (η.n i) := by
  obtain ⟨γ', hγ', hγop, hγsum⟩ := OperatorLayerSorting.exists_sorted_matrix_with_sums γ
  obtain ⟨η', hη', hηop, hηsum⟩ := OperatorLayerSorting.exists_sorted_matrix_with_sums η
  have hsorted : γ'.n = η'.n := sorted_occupations_eq hγ' hη' (hγop.trans (hop.trans hηop.symm))
  have ha := hγsum f hf
  have hb := hηsum f hf
  rw [hsorted] at ha
  exact ⟨ha.1.symm.trans hb.1, ha.2.symm.trans hb.2⟩

/-- Trace norm convergence implies pointwise convergence of sorted occupations. -/
theorem occupation_tendsto {γ : ℕ → DensityMatrix} {η : DensityMatrix}
    (hγ : ∀ k, Antitone (γ k).n) (hη : Antitone η.n)
    (hconv : Tendsto (fun k => (γ k).traceFunctional) atTop (𝓝 η.traceFunctional)) (j : ℕ) :
    Tendsto (fun k => (γ k).n j) atTop (𝓝 (η.n j)) := by
  have hd : Tendsto (fun k => (γ k).traceDistance η) atTop (𝓝 0) := by
    simpa only [traceDistance, sub_self, norm_zero] using (hconv.sub_const η.traceFunctional).norm
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by
    simpa only [Real.norm_eq_abs] using occupation_difference_le (γ k) η (hγ k) hη j) hd

end ThermalCrystals.OperatorLayerEigenvalues
