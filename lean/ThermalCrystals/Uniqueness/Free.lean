import ThermalCrystals.Uniqueness.Gibbs
import ThermalCrystals.Uniqueness.Basis
import ThermalCrystals.LatticeSums
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The actual free FD state is trace summable in every fibre. -/
theorem free_fd_summable (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    Summable fun i => fd β μ ((freeEigenbasis L κ).ε i) :=
  freeEnum.summable_iff.mpr (summable_fd_kin_of_mem_BZ L hβ μ hκ)

/-- Gaussian domination gives genuine summability of the free grand-potential
series. This is not inferred from a cancellation of divergent energy/entropy sums. -/
theorem free_grand_potential_summable (L : Lattice) {β : ℝ} (hβ : 0 < β)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    Summable fun i => (freeEigenbasis L κ).ε i * fd β 0 ((freeEigenbasis L κ).ε i) -
      fdEntropy (fd β 0 ((freeEigenbasis L κ).ε i)) / β := by
  obtain ⟨D, hD⟩ := tsum_exp_neg_kin_le L hβ
  have he (n : Fin 3 → ℤ) :
      ‖L.kin κ n * fd β 0 (L.kin κ n) - fdEntropy (fd β 0 (L.kin κ n)) / β‖ ≤
      (2 / β) * Real.exp (-(β * L.kin κ n)) := by
    have hh := fd_gibbs_value hβ 0 (L.kin κ n)
    simp only [sub_zero] at hh
    rw [hh, norm_mul, Real.norm_eq_abs, abs_of_neg (neg_neg_of_pos (div_pos (by norm_num) hβ) : -(2 / β) < 0)]
    have hlog0 : 0 ≤ Real.log (1 + Real.exp (-(β * L.kin κ n))) :=
      Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hlog0]
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-(β * L.kin κ n)))
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / β)]
  have hs : Summable fun n => L.kin κ n * fd β 0 (L.kin κ n) -
      fdEntropy (fd β 0 (L.kin κ n)) / β :=
    Summable.of_norm_bounded ((hD κ hκ).1.mul_left (2 / β)) he
  change Summable (fun i => L.kin κ (freeEnum i) * fd β 0 (L.kin κ (freeEnum i)) -
    fdEntropy (fd β 0 (L.kin κ (freeEnum i))) / β)
  exact (freeEnum.summable_iff (f := fun n => L.kin κ n * fd β 0 (L.kin κ n) -
    fdEntropy (fd β 0 (L.kin κ n)) / β)).mpr hs

/-- Nonzero infinite-orbital FD-operator probe in the canonical free basis. -/
theorem free_fd_operator_probe (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    ∃ hs : Summable (fun i => fd β μ ((freeEigenbasis L κ).ε i)),
      occupationOperator (hilbertBasis (freeEigenbasis L κ))
        (fun i => fd β μ ((freeEigenbasis L κ).ε i)) hs
          (hilbertBasis (freeEigenbasis L κ) 0) ≠ 0 := by
  refine ⟨free_fd_summable L hβ μ hκ, ?_⟩
  rw [occupationOperator_basis]
  apply smul_ne_zero
  · exact_mod_cast (fd_pos β μ ((freeEigenbasis L κ).ε 0)).ne'
  · intro hzero
    have hh := (hilbertBasis (freeEigenbasis L κ)).orthonormal.norm_eq_one 0
    rw [hzero, norm_zero] at hh
    norm_num at hh
end ThermalCrystals.Uniqueness
