import ThermalCrystals.PhysicalSpectatorRankOne

/-! # Relabelling the spectators of a tagged physical ket

A projection onto one orbital of the first tag commutes with every permutation
fixing that tag. Thus its image of an alternating state is still alternating in
every other tag, for the original spin-position measure.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.PhysicalSpectator

private abbrev Config (n : ℕ) := Fin n → Cell × Fin 2

private theorem pull_perm (S : Lattice) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun q : Config n => q ∘ σ) (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
  measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

/-- Relabel a subset of spectators by its own physical unitary. -/
theorem tagInsertion_relabel (S : Lattice) {n : ℕ} (τ : Equiv.Perm (Fin n))
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (g : SpaceSpinL2 S n) :
    let σ := Equiv.Perm.decomposeFin.symm ((0 : Fin (n+1)), τ)
    fermionPerm S σ (tagInsertion S 0 u hu g) = tagInsertion S 0 u hu (fermionPerm S τ g) := by
  intro σ
  have drop : QuasiMeasurePreserving (fun q : Config (n+1) => q ∘ Fin.succ)
      (fermionConfigMeasure S (n+1)) (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  let V := tagInsertion S (0 : Fin (n+1)) u hu
  have repr := tagInsertion_ae S (0 : Fin (n+1)) u hu g
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae σ (V g), (pull_perm S σ).quasiMeasurePreserving.ae repr,
    tagInsertion_ae S (0 : Fin (n+1)) u hu (fermionPerm S τ g),
    drop.ae (fermionPerm_apply_ae τ g)] with q h₁ h₂ h₃ h₄
  change (fermionPerm S σ (V g)) q = V g (q ∘ σ) at h₁
  change V g (q ∘ σ) = u (q (σ 0)) * g ((q ∘ σ) ∘ Fin.succ) at h₂
  change V (fermionPerm S τ g) q = u (q 0) * (fermionPerm S τ g) (q ∘ Fin.succ) at h₃
  change (fermionPerm S τ g) (q ∘ Fin.succ) = g ((q ∘ Fin.succ) ∘ τ) at h₄
  have relabel : (q ∘ σ) ∘ Fin.succ = (q ∘ Fin.succ) ∘ τ := by
    funext k
    simp [σ, Function.comp_apply]
  rw [h₁, h₂, h₃, h₄, relabel, show σ 0 = 0 by simp [σ]]

/-- The physical rank-one orbital projection commutes with every permutation
of the other tags, including the adjoint side of the projection. -/
theorem tagModeProjection_relabel (S : Lattice) {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (hσ : σ 0 = 0) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : SpaceSpinL2 S (n+1)) :
    fermionPerm S σ (tagModeProjection S 0 u hu ψ) = tagModeProjection S 0 u hu (fermionPerm S σ ψ) := by
  let τ := (Equiv.Perm.decomposeFin σ).2
  have repr : Equiv.Perm.decomposeFin.symm ((0 : Fin (n+1)), τ) = σ := by
    have entry : (Equiv.Perm.decomposeFin σ).1 = σ 0 := by
      conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ]
      exact (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm
    rw [← hσ, ← entry]
    exact Equiv.Perm.decomposeFin.symm_apply_apply σ
  let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
  have intertwine (g : SpaceSpinL2 S n) : fermionPerm S σ (V g) = V (fermionPerm S τ g) := by
    rw [← repr]
    exact tagInsertion_relabel S τ u hu g
  have adj : fermionPerm S τ (V.adjoint ψ) = V.adjoint (fermionPerm S σ ψ) := by
    apply ext_inner_left ℂ
    intro g
    obtain ⟨g,rfl⟩ := (fermionPerm S τ).surjective g
    rw [fermionPerm_unitary, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← intertwine, fermionPerm_unitary]
  change fermionPerm S σ (V (V.adjoint ψ)) = V (V.adjoint (fermionPerm S σ ψ))
  rw [intertwine, adj]

end ThermalCrystals.PhysicalSpectator
