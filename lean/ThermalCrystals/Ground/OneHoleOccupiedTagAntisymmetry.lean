import ThermalCrystals.Ground.OneHoleEvenMomentGate
import ThermalCrystals.Ground.OneHoleOccupiedTagFubini

/-! # A canonical selected-tag multiplier preserves spectator antisymmetry -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic OneHoleOccupiedField SpectatorSymbol
open private tagJoin_comp_perm ae_spaceSpin from ThermalCrystals.Ground.SpectatorFormSlice

/-- An (H^1) multiplier may single out the tag, provided it is invariant
under relabeling the spectator coordinates. Such a multiplier preserves
fermionicity on almost every spectator slice. -/
theorem ae_tagSlice_mem_fermionSpace_of_localized {S : Lattice} {N n : ℕ}
    (hN : N = n+1) {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N)
    (g : Rep N)
    (hg : ∀ (p : Cell × Fin 2) (q : SectorConfig n) (τ : Equiv.Perm (Fin n)),
      g (tagJoin hN (p, q ∘ τ)) = g (tagJoin hN (p, q))) :
    ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2, tagSlice S hN (mult S g ψ) (x, σ) ∈ FermionSpace S n := by
  let w := mult S g ψ
  have hjoint : ∀ᵐ p ∂(spaceSpinMeasure S).prod (fermionConfigMeasure S n),
      w (tagJoin hN p) = (g (tagJoin hN p) : ℂ) * ψ (tagJoin hN p) :=
    (measurePreserving_tagJoin S hN).quasiMeasurePreserving.ae (mult_ae S g ψ)
  have hread := ae_spaceSpin S (Measure.ae_ae_of_ae_prod hjoint)
  filter_upwards [hread, ae_tagSlice_mem_fermionSpace S hN hψ, ae_tagSlice_coeFn S hN w,
    ae_tagSlice_coeFn S hN ψ] with x hx hf hw hp σ
  let U := tagSlice S hN w (x, σ)
  let P := tagSlice S hN ψ (x, σ)
  have he : ⇑U =ᵐ[fermionConfigMeasure S n]
      fun q => (g (tagJoin hN ((x, σ), q)) : ℂ) * P q := by
    filter_upwards [hw σ, hp σ, hx σ] with q h1 h2 h3
    rw [h1, h2, h3]
  change U ∈ FermionSpace S n
  rw [mem_fermionSpace]
  intro τ
  have hmp : MeasurePreserving (fun q : SectorConfig n => q ∘ τ)
      (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      τ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  let a := ((Equiv.Perm.sign τ : ℤ) : ℂ)
  have hP := (mem_fermionSpace P).1 (hf σ) τ
  have hPar : ∀ᵐ q ∂fermionConfigMeasure S n, P (q ∘ τ) = a * P q := by
    filter_upwards [fermionPerm_apply_ae τ P, Lp.coeFn_smul a P] with q h1 h2
    rw [← h1, hP, h2]
    rfl
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae τ U, Lp.coeFn_smul a U, he,
    hmp.quasiMeasurePreserving.ae_eq_comp he, hPar] with q h1 h2 h3 h4 h5
  change (fermionPerm S τ U) q = (a • U) q
  have h4' : U (q ∘ τ) = (g (tagJoin hN ((x, σ), q ∘ τ)) : ℂ) * P (q ∘ τ) := h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4', hg, h5]
  ring

/-- For a permutation-invariant field component, the actual p=4 gate
at the canonical tag leaves the spectators antisymmetric. -/
theorem evenMoment_canonical_tagSlice_mem_fermionSpace (pwr : ℕ) {S : Lattice} {N n : ℕ}
    (hN : N = n+1) {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N)
    {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y))
    (hperm : ∀ q : Fin N → Cell, ∀ τ : Equiv.Perm (Fin N), Y (q ∘ τ) = Y q)
    (sgn : ℝ) :
    ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2,
      tagSlice S hN (mult S (evenMomentGate pwr hχ hY (tagSlot hN) sgn) ψ) (x, σ) ∈
        FermionSpace S n := by
  subst N
  apply ae_tagSlice_mem_fermionSpace_of_localized rfl hψ
  intro p q τ
  let e : Equiv.Perm (Fin (n+1)) := Equiv.Perm.decomposeFin.symm ((0 : Fin (n+1)), τ)
  let c : Fin (n+1) → Cell := fun j => (tagJoin rfl (p, q) j).1
  have he : e 0 = 0 := by simp [e]
  have hq : tagJoin rfl (p, q ∘ τ) = tagJoin rfl (p, q) ∘ e := tagJoin_comp_perm τ p q
  rw [hq]
  change evenMomentSymbol pwr χ Y 0 sgn (c ∘ e) = evenMomentSymbol pwr χ Y 0 sgn c
  rw [evenMomentSymbol_perm pwr χ Y e c (hperm c e), he]

end ThermalCrystals.Ground
