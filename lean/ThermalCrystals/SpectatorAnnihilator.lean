module

public import ThermalCrystals.SpectatorOccupation

/-!
# Annihilation of an electron on the antisymmetric space

Removing an electron in a normalized orbital, with the factor `√(n+1)`, maps the antisymmetric
states of `n+1` electrons to those of `n` electrons with norm at most one. The adjoint inserts the
orbital. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Spectator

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

/-- The annihilation operator of the normalized orbital `u`: contraction of the first electron
with `u`, times `√(n+1)`. -/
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
  have cap := card_mul_contraction_le S n u hu (Finset.mem_univ 0)
    fun σ _ => (mem_fermionSpace ψ.val).mp ψ.property σ
  have diag : ‖annihilate S n u hu ψ‖^2 = ((n:ℝ)+1) * ‖V.adjoint ψ.val‖^2 := by
    change ‖(Real.sqrt (n+1) : ℂ) • V.adjoint ψ.val‖^2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at cap
  rw [← diag] at cap
  rw [one_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) cap

/-- The operator that removes an electron from the orbital `u`, applies the operator `J` to the
other electrons and inserts an electron in the orbital `f`. -/
def neutralTransfer (S : Lattice) (n : ℕ)
    (f u : Lp ℂ 2 (spaceSpinMeasure S)) (hf : ‖f‖ = 1) (hu : ‖u‖ = 1)
    (J : FermionSpace S n →L[ℂ] FermionSpace S n) :
    FermionSpace S (n+1) →L[ℂ] FermionSpace S (n+1) :=
  (annihilate S n f hf).adjoint.comp (J.comp (annihilate S n u hu))

end ThermalCrystals.Spectator
