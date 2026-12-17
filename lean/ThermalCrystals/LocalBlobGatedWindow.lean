import ThermalCrystals.LocalBlobCellWindow
import ThermalCrystals.GibbsRadialBoundaryTrial

/-! # Physical gate clearance for the scaled windows on the supercell sequence -/
noncomputable section
open Set Finset MeasureTheory
namespace ThermalCrystals.BlobBudget

theorem window_supercell_injectivity (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    greenInjectivityRadius (Λ.supercell l hl) = (l:ℝ)*greenInjectivityRadius Λ := by
  let S := Λ.supercell l hl
  have normvec (m : Fin 3 → ℤ) : ‖greenLatticeVector S m‖ = (l:ℝ)*‖greenLatticeVector Λ m‖ := by
    have scale : greenLatticeVector S m = (l:ℝ) • greenLatticeVector Λ m := by
      simp [greenLatticeVector,fromCoord,S,Lattice.supercell,Matrix.smul_mulVec,WithLp.toLp_smul]
    rw [scale,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  obtain ⟨_,⟨m,hm,eqm⟩,min⟩ := greenInjectivityRadius_spec Λ
  obtain ⟨_,⟨k,hk,eqk⟩,lower⟩ := greenInjectivityRadius_spec S
  have h₁ := lower m hm
  rw [normvec,eqm] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (min k hk) (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
  rw [← normvec,eqk] at h₂
  change greenInjectivityRadius S = _
  linarith

end ThermalCrystals.BlobBudget
