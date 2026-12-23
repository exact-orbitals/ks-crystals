module

public import ThermalCrystals.SpectatorColumns
public import ThermalCrystals.TransferDetailedBalance

/-!
# Detailed balance for operators in the Gibbs state

For the transitions that raise the energy by at most `R`, the matrix elements of an operator in
the Gibbs state are bounded by those of its adjoint, with a factor `exp(βR/2)`. -/

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ThermalCrystals.Interacting

open Spectator

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "H" => SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)

theorem gibbs_norm_sq_summable (B : GibbsCell M β l hl) (A : H →L[ℂ] H) :
    Summable (fun j => canonicalGibbs B.levels j * ‖A (B.ψ j)‖^2) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _))
    _ ((canonicalGibbs_summable B.levels).mul_right (‖A‖^2))
  intro j
  apply mul_le_mul_of_nonneg_left _ (canonicalGibbs_pos _ _).le
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [B.ortho.norm_eq_one j] using A.le_opNorm (B.ψ j)

/-- The matrix of `A Γ^(1/2)` in the eigenbasis, for the Gibbs state `Γ`. -/
def GibbsCell.operatorColumn (B : GibbsCell M β l hl) (A : H →L[ℂ] H) : EnergyColumns ℕ :=
  B.thermalColumn (fun j => A (B.ψ j)) (gibbs_norm_sq_summable B A)

/-- The matrix element of `A` from the eigenstate `j` to the eigenstate `i`. -/
def GibbsCell.transferMatrix (B : GibbsCell M β l hl) (A : H →L[ℂ] H) (i j : ℕ) : ℂ :=
  inner ℂ (B.ψ i) (A (B.ψ j))

/-- The squared matrix elements of `A`, weighted by the Gibbs weight of the initial state, add up
to at most the mean of `‖A ψ‖²` in the Gibbs state. -/
theorem GibbsCell.transferMatrix_cost (B : GibbsCell M β l hl) (A : H →L[ℂ] H) :
    let cost := fun a : ℕ × ℕ => canonicalGibbs B.levels a.2 * ‖B.transferMatrix A a.1 a.2‖^2
    Summable cost ∧ (∑' a, cost a) ≤ ∑' j, canonicalGibbs B.levels j * ‖A (B.ψ j)‖^2 := by
  intro cost
  have bound := B.thermalEntry_norm_sq (fun j => A (B.ψ j)) (gibbs_norm_sq_summable B A)
  have eqn (a : ℕ × ℕ) : ‖B.thermalEntry (fun j => A (B.ψ j)) a‖^2 = cost a :=
    B.thermalEntry_sq _ a.1 a.2
  exact ⟨bound.1.congr eqn, (tsum_congr eqn).symm.le.trans bound.2⟩

/-- The squared matrix elements of `A`, weighted by the Gibbs weight of the final state, add up to
at most the mean of `‖A* ψ‖²` in the Gibbs state. -/
theorem GibbsCell.reverseTransferMatrix_cost (B : GibbsCell M β l hl) (A : H →L[ℂ] H) :
    let cost := fun a : ℕ × ℕ => canonicalGibbs B.levels a.2 * ‖B.transferMatrix A a.2 a.1‖^2
    Summable cost ∧ (∑' a, cost a) ≤ ∑' j, canonicalGibbs B.levels j * ‖A.adjoint (B.ψ j)‖^2 := by
  intro cost
  have bound := B.transferMatrix_cost A.adjoint
  have eqn (a : ℕ × ℕ) : canonicalGibbs B.levels a.2 *
      ‖B.transferMatrix A.adjoint a.1 a.2‖^2 = cost a := by
    change _ * ‖inner ℂ _ (A.adjoint _)‖^2 = _ * ‖inner ℂ _ (A _)‖^2
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  exact ⟨bound.1.congr eqn, (tsum_congr eqn).symm.le.trans bound.2⟩

/-- The Hilbert–Schmidt pairing of `U Γ^(1/2)` and `W Γ^(1/2)`, restricted to the transitions that
raise the energy by at most `R`. -/
def GibbsCell.lowOperatorPairing (B : GibbsCell M β l hl) (U W : H →L[ℂ] H) (R : ℝ) : ℂ :=
  ∑' a, lowTransferTerm B.levels.β (canonicalPartition B.levels) R B.levels.energy
    (B.transferMatrix U) (B.transferMatrix W) a

theorem GibbsCell.lowOperatorPairing_bound (B : GibbsCell M β l hl) (U W : H →L[ℂ] H) (R : ℝ) :
    ‖B.lowOperatorPairing U W R‖ ≤
        Real.exp (β * R / 2) *
          Real.sqrt (∑' j, canonicalGibbs B.levels j * ‖U.adjoint (B.ψ j)‖^2) *
          Real.sqrt (∑' j, canonicalGibbs B.levels j * ‖W (B.ψ j)‖^2) := by
  have hu := B.reverseTransferMatrix_cost U
  have hw := B.transferMatrix_cost W
  let sw (a : ℕ × ℕ) := canonicalGibbs B.levels a.1 * ‖B.transferMatrix W a.2 a.1‖^2
  have hws : Summable sw := hw.1.prod_symm
  have swap : (∑' a, sw a) = ∑' a : ℕ × ℕ,
      canonicalGibbs B.levels a.2 * ‖B.transferMatrix W a.1 a.2‖^2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun a : ℕ × ℕ => canonicalGibbs B.levels a.2 * ‖B.transferMatrix W a.1 a.2‖^2)
  have low := transfer_below_cutoff B.levels.β (canonicalPartition B.levels) R B.levels.energy
    (B.transferMatrix U) (B.transferMatrix W) B.levels.beta_pos (canonicalPartition_pos B.levels)
    hu.1 hws
  apply (low.2.1.trans low.2.2).trans
  have temperature := congrArg (fun b : ℝ => Real.exp (b * R / 2)) B.temperature
  rw [← temperature]
  apply mul_le_mul _ (Real.sqrt_le_sqrt (swap.le.trans hw.2)) (Real.sqrt_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2) (Real.exp_pos _).le

/-- The restricted pairing is the inner product with the part of `W Γ^(1/2)` that remains after
the transitions of energy above `R` are removed. -/
theorem GibbsCell.lowOperatorPairing_eq_inner (B : GibbsCell M β l hl) (U W : H →L[ℂ] H) (R : ℝ) :
    inner ℂ (B.operatorColumn U) (B.operatorColumn W - highTransfer B.levels.energy R (B.operatorColumn W))
      = B.lowOperatorPairing U W R := by
  let E := B.levels.energy
  let t := lowTransferTerm B.levels.β (canonicalPartition B.levels) R E
    (B.transferMatrix U) (B.transferMatrix W)
  have coeff (a : ℕ × ℕ) :
      inner ℂ (B.operatorColumn U a)
        ((B.operatorColumn W - highTransfer E R (B.operatorColumn W)) a) = t (a.2,a.1) := by
    obtain ⟨i,j⟩ := a
    by_cases hc : R < E i - E j
    · simp [t, lowTransferTerm, transferEnergy, hc, not_le.mpr hc]
    · simp only [t, lowTransferTerm, lp.coeFn_sub, Pi.sub_apply, highTransfer_entry,
        transferEnergy, hc, ite_false, sub_zero, le_of_not_gt hc, ite_true]
      change inner ℂ ((Real.sqrt (canonicalGibbs B.levels j) : ℂ) * B.transferMatrix U i j)
          ((Real.sqrt (canonicalGibbs B.levels j) : ℂ) * B.transferMatrix W i j) =
        (canonicalGibbs B.levels j : ℂ) * star (B.transferMatrix U i j) * B.transferMatrix W i j
      have sq : (Real.sqrt (canonicalGibbs B.levels j) : ℂ)^2 =
          (canonicalGibbs B.levels j : ℂ) := by
        exact_mod_cast Real.sq_sqrt (canonicalGibbs_pos _ _).le
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
      linear_combination (starRingEnd ℂ (B.transferMatrix U i j)) * B.transferMatrix W i j * sq
  exact (lp.inner_eq_tsum _ _).trans ((tsum_congr coeff).trans ((Equiv.prodComm ℕ ℕ).tsum_eq t))

theorem GibbsCell.lowTransfer_operator_bound (B : GibbsCell M β l hl) (U W : H →L[ℂ] H) (R : ℝ) :
    ‖inner ℂ (B.operatorColumn U)
      (B.operatorColumn W - highTransfer B.levels.energy R (B.operatorColumn W))‖ ≤
        Real.exp (β * R / 2) *
          Real.sqrt (∑' j, canonicalGibbs B.levels j * ‖U.adjoint (B.ψ j)‖^2) *
          Real.sqrt (∑' j, canonicalGibbs B.levels j * ‖W (B.ψ j)‖^2) := by
  rw [B.lowOperatorPairing_eq_inner]
  exact B.lowOperatorPairing_bound U W R

end ThermalCrystals.Interacting
