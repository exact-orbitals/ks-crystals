module

public import ThermalCrystals.SpectatorColumns

/-! # The trace of a product as a sum over the eigenstates -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "H" => SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)

/-- The inner product of the matrices of two families `v` and `w` is the sum of `⟨v_j, w_j⟩` with
the Gibbs weights. -/
theorem GibbsCell.thermalColumn_inner_hasSum (B : GibbsCell M β l hl) (v w : ℕ → H)
    (hv : Summable fun j => canonicalGibbs B.levels j * ‖v j‖^2)
    (hw : Summable fun j => canonicalGibbs B.levels j * ‖w j‖^2)
    (sector : ∀ j, w j ∈ B.trace.space _) :
    HasSum (fun j => (canonicalGibbs B.levels j : ℂ) * inner ℂ (v j) (w j))
      (inner ℂ (B.thermalColumn v hv) (B.thermalColumn w hw)) := by
  let F (a : ℕ × ℕ) := inner ℂ (B.thermalEntry v (a.2,a.1)) (B.thermalEntry w (a.2,a.1))
  have joint : HasSum F (inner ℂ (B.thermalColumn v hv) (B.thermalColumn w hw)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (lp.hasSum_inner _ _)
  apply joint.prod_fiberwise
  intro j
  have pairing := (innerSL ℂ (v j)).hasSum (B.hasSum_sector_expansion (w j) (sector j))
  have row := pairing.mul_left (canonicalGibbs B.levels j : ℂ)
  apply row.congr_fun
  intro i
  simp only [F,GibbsCell.thermalEntry,innerSL_apply_apply,inner_smul_right,RCLike.inner_apply,
    map_mul,Complex.conj_ofReal,inner_conj_symm]
  have sqr : (Real.sqrt (canonicalGibbs B.levels j) : ℂ)^2 = canonicalGibbs B.levels j := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (canonicalGibbs_pos _ _).le]
  rw [← sqr]
  ring

end ThermalCrystals.Interacting
