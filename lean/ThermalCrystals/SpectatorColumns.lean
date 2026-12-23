module

public import ThermalCrystals.SpectatorLiouvillian
public import ThermalCrystals.GibbsTrialPartition

/-!
# Columns of an operator in the Gibbs state

For every eigenstate `ψ j` of the Hamiltonian let `v j` be a vector of the configuration space,
for example `A ψ j` for an operator `A`. Its coefficients in the eigenbasis, weighted by the
square root of the Gibbs weight of `j`, form a Hilbert–Schmidt matrix, by Bessel's inequality. The
commutator with the Hamiltonian multiplies the entry `(i, j)` by the energy difference, and it is
found by pairing the Hamiltonian applied to `v j` with the eigenstates. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Interacting

open Spectator

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "H" => SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)

/-- The matrix entry of the family `v`, weighted by the square root of the Gibbs weight of the
initial state. -/
def GibbsCell.thermalEntry (B : GibbsCell M β l hl) (v : ℕ → H) (a : ℕ × ℕ) : ℂ :=
  (Real.sqrt (canonicalGibbs B.levels a.2) : ℂ) * inner ℂ (B.ψ a.1) (v a.2)

theorem GibbsCell.thermalEntry_sq (B : GibbsCell M β l hl) (v : ℕ → H) (i j : ℕ) :
    ‖B.thermalEntry v (i,j)‖^2 = canonicalGibbs B.levels j * ‖inner ℂ (B.ψ i) (v j)‖^2 := by
  simp [GibbsCell.thermalEntry, mul_pow, Real.sq_sqrt (canonicalGibbs_pos _ _).le]

theorem GibbsCell.thermalEntry_norm_sq (B : GibbsCell M β l hl) (v : ℕ → H)
    (hv : Summable fun j => canonicalGibbs B.levels j * ‖v j‖^2) :
    Summable (fun a => ‖B.thermalEntry v a‖^2) ∧
      (∑' a, ‖B.thermalEntry v a‖^2) ≤ ∑' j, canonicalGibbs B.levels j * ‖v j‖^2 := by
  let F (a : ℕ × ℕ) := ‖B.thermalEntry v (a.2,a.1)‖^2
  have rows (j : ℕ) : Summable (fun i => F (j,i)) := by
    simpa only [F, GibbsCell.thermalEntry_sq] using ((B.ortho.inner_products_summable (v j)).mul_left
      (canonicalGibbs B.levels j))
  have bound (j : ℕ) : (∑' i, F (j,i)) ≤ canonicalGibbs B.levels j * ‖v j‖^2 := by
    simp only [F, GibbsCell.thermalEntry_sq, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (B.ortho.tsum_inner_products_le (v j))
      (canonicalGibbs_pos _ _).le
  have sums := Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i => sq_nonneg _) bound hv
  have all := (summable_prod_of_nonneg (f := F) (fun a => sq_nonneg _)).2 ⟨rows, sums⟩
  refine ⟨all.prod_symm, ?_⟩
  calc
    _ = ∑' a, F a := ((Equiv.prodComm ℕ ℕ).tsum_eq F)
    _ = ∑' j, ∑' i, F (j,i) := all.tsum_prod' rows
    _ ≤ _ := sums.tsum_le_tsum bound hv

/-- The entries `thermalEntry v` as a square-summable matrix. For `v j = A (ψ j)` it represents `A
Γ^(1/2)`. -/
def GibbsCell.thermalColumn (B : GibbsCell M β l hl) (v : ℕ → H)
    (hv : Summable fun j => canonicalGibbs B.levels j * ‖v j‖^2) : EnergyColumns ℕ :=
  ⟨B.thermalEntry v, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa using (B.thermalEntry_norm_sq v hv).1)⟩

theorem GibbsCell.thermalColumn_norm_sq (B : GibbsCell M β l hl) (v : ℕ → H)
    (hv : Summable fun j => canonicalGibbs B.levels j * ‖v j‖^2) :
    ‖B.thermalColumn v hv‖^2 ≤ ∑' j, canonicalGibbs B.levels j * ‖v j‖^2 := by
  have eqn : ‖B.thermalColumn v hv‖^2 = ∑' a, ‖B.thermalEntry v a‖^2 := by
    change ‖B.thermalColumn v hv‖^2 = ∑' a, ‖B.thermalColumn v hv a‖^2
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (B.thermalColumn v hv)
  rw [eqn]
  exact (B.thermalEntry_norm_sq v hv).2

/-- If `H v_j = E_j v_j + r_j` for every `j`, then the matrix of `v` is in the domain of the
commutator with `H`, and the commutator maps it to the matrix of `r`. -/
theorem GibbsCell.thermalColumn_commutator (B : GibbsCell M β l hl) (v r : ℕ → H)
    (hv : Summable fun j => canonicalGibbs B.levels j * ‖v j‖^2)
    (hr : Summable fun j => canonicalGibbs B.levels j * ‖r j‖^2)
    (graph : ∀ j, sectorMemH2 _ (v j))
    (equation : ∀ j, ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      ((B.levels.energy j : ℂ) • v j + r j : H) x =
        sectorKinOp _ (v j) (graph j) x + (coulomb M l hl B.green x : ℂ) * v j x) :
    ∃ hg : B.thermalColumn v hv ∈ liouvillianDomain B.levels.energy,
      liouvillian B.levels.energy ⟨B.thermalColumn v hv, hg⟩ = B.thermalColumn r hr := by
  have coeff (a : ℕ × ℕ) : (transferEnergy B.levels.energy a : ℂ) * B.thermalEntry v a =
      B.thermalEntry r a := by
    obtain ⟨i,j⟩ := a
    have hj := B.trial_graph_overlap (v j) _ (graph j) (equation j) i
    rw [inner_add_right, inner_smul_right] at hj
    simp only [transferEnergy, Complex.ofReal_sub, GibbsCell.thermalEntry]
    linear_combination -(Real.sqrt (canonicalGibbs B.levels j) : ℂ) * hj
  have hg : B.thermalColumn v hv ∈ liouvillianDomain B.levels.energy := by
    change Memℓp (fun a => (transferEnergy B.levels.energy a : ℂ) * B.thermalEntry v a) 2
    simp only [coeff]
    exact (B.thermalColumn r hr).property
  exact ⟨hg, lp.ext (funext coeff)⟩

/-- If `H v_j = E_j v_j + r_j` for every `j`, then the squared distance between the commutator of
the matrix of `v` and the matrix of `h` is at most the mean of `‖r_j - h_j‖²` in the Gibbs state.
-/
theorem GibbsCell.thermalColumn_graph_defect (B : GibbsCell M β l hl) (v r h : ℕ → H)
    (hv : Summable fun j => canonicalGibbs B.levels j * ‖v j‖^2)
    (hr : Summable fun j => canonicalGibbs B.levels j * ‖r j‖^2)
    (hh : Summable fun j => canonicalGibbs B.levels j * ‖h j‖^2)
    (graph : ∀ j, sectorMemH2 _ (v j))
    (equation : ∀ j, ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      ((B.levels.energy j : ℂ) • v j + r j : H) x =
        sectorKinOp _ (v j) (graph j) x + (coulomb M l hl B.green x : ℂ) * v j x) :
    ∃ hg : B.thermalColumn v hv ∈ liouvillianDomain B.levels.energy,
      ‖liouvillian B.levels.energy ⟨B.thermalColumn v hv, hg⟩ -
        B.thermalColumn h hh‖^2 ≤ ∑' j, canonicalGibbs B.levels j * ‖r j - h j‖^2 := by
  obtain ⟨hg, ident⟩ := B.thermalColumn_commutator v r hv hr graph equation
  have cost : Summable (fun j => canonicalGibbs B.levels j * ‖r j - h j‖^2) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _))
      _ ((hr.add hh).mul_left 2)
    intro j
    have triangle := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (r j) (h j)) 2
    have sq : ‖r j - h j‖^2 ≤ 2 * (‖r j‖^2 + ‖h j‖^2) := by
      nlinarith only [triangle, sq_nonneg (‖r j‖ - ‖h j‖)]
    convert (mul_le_mul_of_nonneg_left sq (canonicalGibbs_pos B.levels j).le) using 1
    ring
  have diff : B.thermalColumn r hr - B.thermalColumn h hh =
      B.thermalColumn (fun j => r j - h j) cost := by
    apply lp.ext
    funext a
    change _ * inner ℂ _ _ - _ * inner ℂ _ _ = _ * inner ℂ _ (_ - _)
    rw [inner_sub_right, mul_sub]
  exact ⟨hg, by rw [ident, diff]; exact B.thermalColumn_norm_sq _ cost⟩

end ThermalCrystals.Interacting
