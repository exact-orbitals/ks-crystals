import ThermalCrystals.PhysicalSpectatorGibbsReadout

/-! # Anticommutation of distinct physical annihilators

Inserting two arbitrary physical orbitals in reverse order exchanges two
labels. Pairing against an alternating input gives the sign. Both normalized
fermionic annihilators carry their actual particle-number factors.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator

private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

theorem swap_double_insert (S : Lattice) {n : ℕ} (f g : Mode S) (z : SpaceSpinL2 S n) :
    fermionPerm S (Equiv.swap (0 : Fin (n+2)) 1) (insertMode S (n+1) f (insertMode S n g z)) =
      insertMode S (n+1) g (insertMode S n f z) := by
  let σ := Equiv.swap (0 : Fin (n+2)) 1
  have perm : MeasurePreserving (fun q : Fin (n+2) → Tag => q ∘ σ)
      (fermionConfigMeasure S (n+2)) (fermionConfigMeasure S (n+2)) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have drop : QuasiMeasurePreserving (fun q : Fin (n+2) → Tag => q ∘ Fin.succ)
      (fermionConfigMeasure S (n+2)) (fermionConfigMeasure S (n+1)) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have rep (u v : Mode S) :
      ⇑(insertMode S (n+1) u (insertMode S n v z)) =ᵐ[fermionConfigMeasure S (n+2)]
        fun q => u (q 0) * (v (q 1) * z (fun i => q i.succ.succ)) := by
    filter_upwards [insertMode_ae S u (insertMode S n v z),drop.ae_eq_comp (insertMode_ae S v z)] with q h₁ h₂
    exact h₁.trans (congrArg (u (q 0) * ·) h₂)
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae σ (insertMode S (n+1) f (insertMode S n g z)),
    perm.quasiMeasurePreserving.ae_eq_comp (rep f g),rep g f] with q hp hq ht
  change insertMode S (n+1) f (insertMode S n g z) (q ∘ σ) = f (q (σ 0)) * (g (q (σ 1)) * z (fun i => q (σ i.succ.succ))) at hq
  rw [hp,hq,ht]
  have rest (i : Fin n) : σ i.succ.succ = i.succ.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)
  simp only [rest,σ,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem removeMode_anticommute (S : Lattice) {n : ℕ} (f g : Mode S) (ψ : FermionSpace S (n+2)) :
    (insertMode S n f).adjoint ((insertMode S (n+1) g).adjoint ψ.val) =
      -(insertMode S n g).adjoint ((insertMode S (n+1) f).adjoint ψ.val) := by
  let σ := Equiv.swap (0 : Fin (n+2)) 1
  have alt : fermionPerm S σ ψ.val = -ψ.val := by
    rw [(mem_fermionSpace _).mp ψ.property σ,Equiv.Perm.sign_swap (by exact Fin.zero_ne_one)]
    simp
  apply ext_inner_left ℂ
  intro z
  rw [inner_neg_right]
  simp only [ContinuousLinearMap.adjoint_inner_right]
  have eqn := fermionPerm_unitary σ (insertMode S (n+1) g (insertMode S n f z)) ψ.val
  rw [swap_double_insert,alt,inner_neg_right] at eqn
  exact eqn.symm

theorem fermion_annihilation_anticommute (S : Lattice) {n : ℕ} (f g : Mode S) (ψ : FermionSpace S (n+2)) :
    (createMode f).adjoint ((createMode g).adjoint ψ) =
      -(createMode g).adjoint ((createMode f).adjoint ψ) := by
  apply Subtype.ext
  change ((createMode f).adjoint ((createMode g).adjoint ψ)).val =
    -((createMode g).adjoint ((createMode f).adjoint ψ)).val
  simp only [createMode_adjoint_val S, map_smul]
  rw [removeMode_anticommute S f g ψ,smul_neg,smul_neg]

end ThermalCrystals.PhysicalSpectator
