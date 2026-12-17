import ThermalCrystals.PhysicalSpectatorOccupation

/-! # A uniformly bounded physical annihilator on the antisymmetric sectors

Removing a normalized space-spin mode maps the physical alternating sector into
the alternating sector with one fewer electron. Its square-root particle-number
factor is essential for the physical integrated density. The Hilbert adjoint
inserts that mode, and two such operations around any spectator contraction
give a bounded number-preserving transfer.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.PhysicalSpectator

private instance {S : Lattice} {n : ℕ} : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

theorem labelled_annihilation_alternating (S : Lattice) {n : ℕ}
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : SpaceSpinL2 S (n+1)) (hψ : ψ ∈ FermionSpace S (n+1)) :
    (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint ψ ∈ FermionSpace S n := by
  let V := tagInsertion S (0 : Fin (n+1)) u hu
  let f := V.toContinuousLinearMap.adjoint ψ
  apply (mem_fermionSpace f).mpr
  intro τ
  let σ := Equiv.Perm.decomposeFin.symm ((0 : Fin (n+1)),τ)
  have sign : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by simp [σ]
  apply V.injective
  calc
    _ = fermionPerm S σ (V f) := (tagInsertion_relabel S τ u hu f).symm
    _ = tagModeProjection S 0 u hu (fermionPerm S σ ψ) :=
      tagModeProjection_relabel S σ (by simp [σ]) u hu ψ
    _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) • V f := by
      rw [(mem_fermionSpace ψ).mp hψ σ, map_smul, sign]
      rfl
    _ = _ := (V.map_smul _ _).symm

/-- A labelled contraction acquires the square root of the electron number in
the physical fermionic annihilator. -/
def annihilate (S : Lattice) (n : ℕ) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) :
    FermionSpace S (n+1) →L[ℂ] FermionSpace S n :=
  let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
  let T := V.adjoint.comp (FermionSpace S (n+1)).subtypeL
  (Real.sqrt (n+1) : ℂ) • T.codRestrict (FermionSpace S n)
    (fun ψ => labelled_annihilation_alternating S u hu ψ.val ψ.property)

theorem annihilate_norm_le (S : Lattice) (n : ℕ) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) :
    ‖annihilate S n u hu‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ψ
  let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
  have cap := one_mode_occupation_le S n u hu ψ.val ψ.property
  have diag : ‖annihilate S n u hu ψ‖^2 = ((n:ℝ)+1) * ‖V.adjoint ψ.val‖^2 := by
    change ‖(Real.sqrt (n+1) : ℂ) • V.adjoint ψ.val‖^2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Nat.cast_add, Nat.cast_one] at cap
  rw [← diag] at cap
  rw [one_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) cap

/-- Remove the donor, apply a bounded spectator weight, and create a
normalized mode in the original sector. The two outer operators retain the same
number of electrons before and after the transfer. -/
def neutralTransfer (S : Lattice) (n : ℕ)
    (f u : Lp ℂ 2 (spaceSpinMeasure S)) (hf : ‖f‖ = 1) (hu : ‖u‖ = 1)
    (J : FermionSpace S n →L[ℂ] FermionSpace S n) :
    FermionSpace S (n+1) →L[ℂ] FermionSpace S (n+1) :=
  (annihilate S n f hf).adjoint.comp (J.comp (annihilate S n u hu))

end ThermalCrystals.PhysicalSpectator
