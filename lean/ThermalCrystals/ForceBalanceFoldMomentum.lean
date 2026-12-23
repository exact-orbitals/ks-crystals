module

public import ThermalCrystals.SupercellGeometry

/-! # The momentum of a frequency of the unit cell -/

@[expose] public noncomputable section
namespace ThermalCrystals.Interacting

/-- The momentum of the frequency `l k` of the supercell is the momentum of the frequency `k` of
the unit cell. -/
theorem folded_tag_momentum (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (k : Fin 3 → ℤ) :
    (Λ.supercell l hl).momentum 0 (l • k) = Λ.momentum 0 k := by
  have hn : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  let : Invertible (l:ℝ) := invertibleOfNonzero hn
  have hm (n : Fin 3 → ℤ) : (Λ.supercell l hl).momentum 0 n = (l:ℝ)⁻¹ • Λ.momentum 0 n := by
    unfold Lattice.momentum Lattice.supercell
    rw [Matrix.inv_smul _ _ Λ.det_ne_zero.isUnit, invOf_eq_inv, Matrix.transpose_smul,
      Matrix.smul_mulVec, smul_comm]
  have scale : Λ.momentum 0 (l • k) = (l:ℝ) • Λ.momentum 0 k := by
    have cast : (fun i => (((l • k) i : ℤ) : ℝ)) = (l:ℝ) • (fun i => (k i:ℝ)) := by
      ext; simp
    simp only [Lattice.momentum,Pi.zero_apply,add_zero,cast,Matrix.mulVec_smul]
    exact smul_comm _ _ _
  rw [hm,scale,smul_smul,inv_mul_cancel₀ hn,one_smul]

end ThermalCrystals.Interacting
