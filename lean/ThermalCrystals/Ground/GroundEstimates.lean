module

public import ThermalCrystals.Ground.CountMoment
public import ThermalCrystals.Ground.GroundFieldEnergy
public import ThermalCrystals.Ground.GroundDensity
public import ThermalCrystals.StateEstimates

/-! # The estimates of the ground ensembles

The ground ensembles satisfy the three basic estimates (`ground_basicEstimates`): detailed balance,
the exponential moment of the count in a small ball, and the bound of the field energy on bounded
sets. All bounds for the density follow as at positive temperature. In particular the densities of
all large supercells are bounded, and so are their Laplacians in `L²` (`ground_density_bounds`).
Hence the densities of every ground sequence have a uniformly convergent subsequence
(`GroundSequence.exists_uniform_subsequence`). -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S" => Λ.supercell l hl
local notation "N" => M.q * l ^ 3

/-- If `(E_i - E_n + λ) ⟨ψ_i, Φ⟩ = ⟨ψ_i, r⟩` for every `i`, where `ψ_n` is a ground state, then
`λ² ‖Φ‖² ≤ ‖r‖²`, because `E_i - E_n + λ ≥ λ`. -/
private theorem transfer_of_ground (E : GroundCell M l hl) {n : ℕ} (hn : E.weight n ≠ 0)
    (Φ r : SpaceSpinL2 S N) (hΦ : Φ ∈ E.cell.trace.space S) {lam : ℝ} (hlam : 0 < lam)
    (overlap : ∀ i, ((E.cell.levels.energy i - E.cell.levels.energy n + lam : ℝ) : ℂ) *
      inner ℂ (E.cell.ψ i) Φ = inner ℂ (E.cell.ψ i) r) :
    lam ^ 2 * ‖Φ‖ ^ 2 ≤ ‖r‖ ^ 2 := by
  have term (i : ℕ) : lam ^ 2 * ‖inner ℂ (E.cell.ψ i) Φ‖ ^ 2 ≤ ‖inner ℂ (E.cell.ψ i) r‖ ^ 2 := by
    rw [← overlap i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 : 0 ≤ E.cell.levels.energy i - E.cell.levels.energy n :=
      sub_nonneg.mpr (E.ground n hn i)
    gcongr
    linarith
  have hpar := E.cell.sector_parseval Φ hΦ
  calc lam ^ 2 * ‖Φ‖ ^ 2 = ∑' i, lam ^ 2 * ‖inner ℂ (E.cell.ψ i) Φ‖ ^ 2 := by
        rw [tsum_mul_left, hpar.tsum_eq]
    _ ≤ ∑' i, ‖inner ℂ (E.cell.ψ i) r‖ ^ 2 := Summable.tsum_le_tsum term
        (hpar.summable.mul_left _) (E.cell.ortho.inner_products_summable r)
    _ ≤ ‖r‖ ^ 2 := E.cell.ortho.tsum_inner_products_le r

/-- **Detailed balance of a ground ensemble.** -/
theorem GroundCell.detailedBalance (E : GroundCell M l hl) : E.toStateMixture.DetailedBalance := by
  intro A J R lam hlam preserve overlap
  have one (j) (hj : j ∈ J) :
      lam ^ 2 * (E.weight j * ‖A (E.cell.ψ j)‖ ^ 2) ≤ E.weight j * ‖R j‖ ^ 2 := by
    by_cases hw : E.weight j = 0
    · simp [hw]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (transfer_of_ground E hw _ (R j) (preserve j hj) hlam
      fun i => overlap i j hj) (E.weight_nonneg j)
  have sum := Finset.sum_le_sum one
  rw [← Finset.mul_sum] at sum
  have residual : 0 ≤ ∑ j ∈ J, E.weight j * ‖R j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (E.weight_nonneg j) (sq_nonneg _)
  have adjoint : 0 ≤ ∑' j, E.weight j * ‖A.adjoint (E.cell.ψ j)‖ ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (E.weight_nonneg j) (sq_nonneg _)
  exact (sum.trans (by linarith)).trans (le_add_of_nonneg_right (by positivity))

/-- **The ground ensembles satisfy the three basic estimates.** -/
theorem ground_basicEstimates (M : NeutralMotif Λ) : BasicEstimates (groundStates M) where
  balance := by
    rintro l hl _ ⟨E, rfl⟩
    exact E.detailedBalance
  moment := groundCountExpMoment M
  field := ground_localFieldBound M

/-- **Bounds of the density.** In every large supercell the density of every ground ensemble is
bounded by `U`, and its Laplacian by `K` in `L²`. -/
theorem ground_density_bounds (M : NeutralMotif Λ) :
    ∃ U ≥ (0 : ℝ), ∃ (K : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u → (∀ x, |u x| ≤ U) ∧
        ∃ g, IsLaplacian Λ u g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal K := by
  obtain ⟨H, hessian⟩ := (ground_basicEstimates M).taggedHessian one_pos
  obtain ⟨L₀, hL⟩ := eventually_atTop.mp hessian
  obtain ⟨U, K, reg⟩ := ground_density_of_hessian M H
  refine ⟨max U 0, le_max_right _ _, K, L₀, fun l hl large E u hu => ?_⟩
  obtain ⟨v, hv, bound, lap⟩ := reg E (hL l large hl E.toStateMixture ⟨E, rfl⟩).2
  rw [hu.unique hv]
  exact ⟨fun x => (bound x).trans (le_max_left _ _), lap⟩

/-- The densities of a ground sequence have a uniformly convergent subsequence. -/
theorem GroundSequence.exists_uniform_subsequence (G : GroundSequence M) :
    ∃ (φ : ℕ → ℕ) (n : Cell → ℝ), StrictMono φ ∧ Continuous n ∧
      TendstoUniformly (fun j => G.density (φ j)) n atTop := by
  obtain ⟨U, -, K, L₀, bound⟩ := ground_density_bounds M
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (G.size_tendsto.eventually_ge_atTop L₀)
  have est (j : ℕ) := bound _ _ (hJ (j + J) (Nat.le_add_left J j)) _ _ (G.isDensity (j + J))
  have h2 (j : ℕ) : eLpNorm (G.density (j + J)) 2 μcell ≤ ENNReal.ofReal (max U K) ∧
      ∃ g, IsLaplacian Λ (G.density (j + J)) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal (max U K) := by
    obtain ⟨sup, g, lap, hg⟩ := est j
    refine ⟨?_, g, lap, hg.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
    have h := eLpNorm_le_of_ae_bound (p := 2) (μ := μcell) (C := max U K)
      (G.isDensity (j + J)).1.aestronglyMeasurable
      (ae_of_all _ fun x => (sup x).trans (le_max_left _ _))
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using h
  obtain ⟨φ, n, hφ, hn, lim⟩ := h2_uniform_subseq Λ (fun j => G.density (j + J))
    (fun j => (G.isDensity _).1) ⟨max U K, h2⟩
  exact ⟨fun j => φ j + J, n, fun _ _ h => Nat.add_lt_add_right (hφ h) J, hn, lim⟩

end ThermalCrystals.Ground
