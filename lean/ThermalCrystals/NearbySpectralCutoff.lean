module

public import ThermalCrystals.GammaVariational
public import ThermalCrystals.SpectralLimitDensity

/-! Projection onto the finitely many eigenstates with energy at most `e + 1`, and a bound of the
projected function by the Fermi–Dirac density. -/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.NearbyCutoff
open ThermalCrystals.Uniqueness

variable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}

/-- If the occupations are summable, only finitely many eigenvalues are at most `e + 1`. -/
theorem finite_lowModes (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hs : Summable fun i => fd β μ (E.ε i)) : {i | E.ε i ≤ e+1}.Finite := by
  have hp := (ENNReal.ofReal_pos.mpr (fd_pos β μ (e+1))).ne'
  exact (ENNReal.finite_const_le_of_tsum_ne_top hs.tsum_ofReal_ne_top hp).subset
    (fun i hi => ENNReal.ofReal_le_ofReal ((fd_strictAnti hβ μ).antitone hi))

/-- The indices of the eigenvalues at most `e + 1`. -/
def lowModes (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hs : Summable fun i => fd β μ (E.ε i)) : Finset ℕ :=
  (finite_lowModes E β μ e hβ hs).toFinset

@[simp] theorem mem_lowModes (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hs : Summable fun i => fd β μ (E.ε i)) (i : ℕ) :
    i ∈ lowModes E β μ e hβ hs ↔ E.ε i ≤ e+1 := Set.Finite.mem_toFinset _

/-- The projection of `g` onto the span of the eigenfunctions with index in `S`. -/
def project (E : Eigenbasis L v κ) (S : Finset ℕ) (g : Cell → ℂ) (x : Cell) : ℂ :=
  ∑ i ∈ S, inner2 (E.φ i) g * E.φ i x

theorem project_memLp (E : Eigenbasis L v κ) (S : Finset ℕ) (g : Cell → ℂ) :
    MemLp (project E S g) 2 μcell := by
  exact memLp_finsetSum S (f := fun i x => inner2 (E.φ i) g * E.φ i x) (fun i _ => (E.memL2 i).const_smul (inner2 (E.φ i) g))

/-- For a normalized `g`, the occupation at energy `e + 1` times `|(P g)(x)|²` is at most the
density at `x`, by the Cauchy–Schwarz inequality. -/
theorem fd_projection_le (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hfd : Summable fun i => fd β μ (E.ε i)) {g : Cell → ℂ} (hg : MemLp g 2 μcell)
    (hn : (inner2 g g).re = 1) (x : Cell)
    (hx : Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖^2) :
    fd β μ (e+1) * ‖project E (lowModes E β μ e hβ hfd) g x‖^2 ≤ fibreDensity β μ E x := by
  let S := lowModes E β μ e hβ hfd
  let c := fun i => inner2 (E.φ i) g
  have hc : (∑ i ∈ S, ‖c i‖^2) ≤ 1 := by
    have h := canonical_parseval E hg
    exact (h.summable.sum_le_tsum S (fun i _ => sq_nonneg _)).trans_eq (h.tsum_eq.trans hn)
  have hp : ‖project E S g x‖^2 ≤ ∑ i ∈ S, ‖E.φ i x‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => c i * E.φ i x)) 2
    simp only [norm_mul] at h
    refine h.trans ((Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖c i‖) (fun i => ‖E.φ i x‖)).trans ?_)
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc
  apply (mul_le_mul_of_nonneg_left hp (fd_pos _ _ _).le).trans
  rw [Finset.mul_sum]
  apply le_trans _ (hx.sum_le_tsum S (fun i _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)))
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    ((fd_strictAnti hβ μ).antitone ((mem_lowModes E β μ e hβ hfd i).mp hi)) (sq_nonneg _)

theorem inner_project (E : Eigenbasis L v κ) (S : Finset ℕ) (g : Cell → ℂ) (i : ℕ) :
    inner2 (E.φ i) (project E S g) = if i ∈ S then inner2 (E.φ i) g else 0 := by
  classical
  let c := fun j => inner2 (E.φ j) g
  calc
    _ = ∫ x, ∑ j ∈ S, c j * (conj (E.φ i x) * E.φ j x) ∂μcell := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [project, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [c]; ring
    _ = ∑ j ∈ S, c j * inner2 (E.φ i) (E.φ j) := by
      rw [integral_finsetSum S (fun j _ => (inner2_pair_integrable (E.memL2 i) (E.memL2 j)).const_mul (c j))]
      simp only [integral_const_mul,inner2]
    _ = _ := by simp [E.orthonormal, c, mul_ite]

end ThermalCrystals.NearbyCutoff
