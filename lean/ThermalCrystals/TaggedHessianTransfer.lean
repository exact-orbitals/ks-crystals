module

public import ThermalCrystals.SpectatorBalance
public import ThermalCrystals.CanonicalSpectralJensen

/-! # Detailed balance for an operator between Gibbs eigenfunctions -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "H" => SpaceSpinL2 S (M.q*l^3)

/-- Parseval's identity for the Gibbs eigenfunctions in their sector. -/
theorem GibbsCell.sector_parseval (B : GibbsCell M β l hl) (u : H) (hu : u ∈ B.trace.space S) :
    HasSum (fun i => ‖inner ℂ (B.ψ i) u‖^2) (‖u‖^2) := by
  have h := Complex.reCLM.hasSum ((innerSL ℂ u).hasSum (B.hasSum_sector_expansion u hu))
  simp only [innerSL_apply_apply, inner_smul_right, Complex.reCLM_apply] at h
  convert h using 1
  · funext i
    rw [← inner_conj_symm (𝕜 := ℂ) u (B.ψ i),mul_comm (inner ℂ (B.ψ i) u) _,Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm

/-- **Detailed balance.** Let `A` satisfy `(E_i - E_j + λ) ⟨Ψ_i, A Ψ_j⟩ = ⟨Ψ_i, R_j⟩`. Then `λ²`
times the Gibbs sum of `‖A Ψ_j‖²` is at most twice the Gibbs sum of `‖R_j‖²` plus a term with the
adjoint of `A` and the factor `λ e^{-βλ/4}`. -/
theorem GibbsCell.tagged_transfer_coefficients (B : GibbsCell M β l hl) (A : H →L[ℂ] H)
    (R : ℕ → H) {lam : ℝ} (hlam : 0 < lam)
    (preserve : ∀ j, A (B.ψ j) ∈ B.trace.space S)
    (overlap : ∀ i j, ((B.levels.energy i-B.levels.energy j+lam : ℝ):ℂ) *
      inner ℂ (B.ψ i) (A (B.ψ j)) = inner ℂ (B.ψ i) (R j))
    (cost : Summable fun j => canonicalGibbs B.levels j * ‖R j‖^2) :
    lam^2 * (∑' j, canonicalGibbs B.levels j * ‖A (B.ψ j)‖^2) ≤
      2*(∑' j, canonicalGibbs B.levels j * ‖R j‖^2) +
        (2*(∑' j, canonicalGibbs B.levels j * ‖A.adjoint (B.ψ j)‖^2)/(Real.exp 1*β)) *
          lam * Real.exp (-β*lam/4) := by
  let E := B.levels.energy
  let p := canonicalGibbs B.levels
  let a (k : ℕ × ℕ) := B.transferMatrix A k.1 k.2
  let w (k : ℕ × ℕ) := p k.2 * ‖a k‖^2
  let z (k : ℕ × ℕ) := p k.2 * ‖inner ℂ (B.ψ k.1) (R k.2)‖^2
  have hM (k : ℕ × ℕ) : canonicalModeRemainder E a lam k = inner ℂ (B.ψ k.1) (R k.2) :=
    overlap k.1 k.2
  have wS : Summable w := (B.transferMatrix_cost A).1
  have zB := B.thermalEntry_norm_sq R cost
  have zz (k : ℕ × ℕ) : ‖B.thermalEntry R k‖^2 = z k := B.thermalEntry_sq R k.1 k.2
  have zS : Summable z := zB.1.congr zz
  have zle : (∑' k,z k) ≤ ∑' j,p j * ‖R j‖^2 := (tsum_congr zz).symm.le.trans zB.2
  have zr (k) : z k = w k * (E k.1-E k.2+lam)^2 := by
    dsimp only [w,z]
    rw [← hM]
    simp only [canonicalModeRemainder,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have data : CanonicalSpectralData B.levels.β E a := {
    beta_pos := B.levels.beta_pos
    partition_summable := B.levels.summable
    source_summable := wS
    target_summable := (B.reverseTransferMatrix_cost A).1.prod_symm
    energy_abs_summable := by
      apply Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)) (abs_nonneg _)) _ (zS.add (wS.mul_right (1+|lam|)))
      intro k
      change w k * |E k.1-E k.2| ≤ z k + w k * (1+|lam|)
      rw [zr,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _))
      have h := abs_sub (E k.1-E k.2+lam) lam
      rw [add_sub_cancel_right] at h
      nlinarith [sq_nonneg (|(E k.1-E k.2+lam)|-1),sq_abs (E k.1-E k.2+lam)] }
  have rem : Summable (canonicalTransitionWeight B.levels.β E data.partition_summable (canonicalModeRemainder E a lam)) :=
    zS.congr (fun k => by change _ = p k.2 * _; rw [hM])
  have remle : data.remainderMass lam rem ≤ ∑' j,p j * ‖R j‖^2 := by
    apply le_trans _ zle
    exact (tsum_congr (fun k => by change p k.2 * _ = z k; rw [hM])).le
  have rev := B.reverseTransferMatrix_cost A
  have reverse : data.targetMass ≤ ∑' j, p j * ‖A.adjoint (B.ψ j)‖^2 := by
    refine le_trans ?_ rev.2
    exact ((Equiv.prodComm ℕ ℕ).tsum_eq (fun k : ℕ × ℕ => p k.2 * ‖a k.swap‖^2)).le
  have rows (j : ℕ) : HasSum (fun i => w (i,j)) (p j*‖A (B.ψ j)‖^2) :=
    (B.sector_parseval _ (preserve j)).mul_left _
  have source : data.sourceMass = ∑' j,p j*‖A (B.ψ j)‖^2 := by
    change (∑' k, w k) = _
    rw [←(Equiv.prodComm ℕ ℕ).tsum_eq w]
    change (∑' k : ℕ × ℕ, w k.swap) = _
    rw [wS.prod_symm.tsum_prod' (fun j => (rows j).summable)]
    exact tsum_congr fun j => (rows j).tsum_eq
  have h := thermal_mode_bound data hlam rem
  rw [source] at h
  have ht := B.temperature
  have hd : Real.exp 1 * B.levels.β = Real.exp 1 * β := congrArg (Real.exp 1 * ·) ht
  have he : Real.exp (-B.levels.β*lam/4) = Real.exp (-β*lam/4) := congrArg (fun t : ℝ => Real.exp (-t*lam/4)) ht
  rw [hd,he] at h
  have hβ := ht ▸ B.levels.beta_pos
  apply h.trans
  exact add_le_add (mul_le_mul_of_nonneg_left remle (by norm_num))
    (by gcongr)

end ThermalCrystals.Interacting
