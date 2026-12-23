module

public import ThermalCrystals.SpectatorLocalOrbitalBlocks
public import ThermalCrystals.SpectatorLocalOrbitalUnit
public import ThermalCrystals.SpectatorLocalOrbitalOccupation

/-! # The occupation of an orbital is invariant under primitive translations -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting

/-- The orbital `u` translated by `y`, with spin `s`. -/
private abbrev translatedOrbital (S : Lattice) (s : Fin 2) (u : OrbitalProfile) (y : Cell) :=
  orbitalSpinLift S s (orbitalTranslate u y)

private theorem translated_insertion (S : Lattice) (s : Fin 2) (u : OrbitalProfile)
    (t y : Cell) {n : ℕ} (z : SpaceSpinL2 S n) :
    spatialTranslate S t (insertMode S n (translatedOrbital S s u y) z) =
      insertMode S n (translatedOrbital S s u (y-t)) (spatialTranslate S t z) := by
  let F := translatedOrbital S s u
  have eqn := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp eqn.quasiMeasurePreserving
  have tail := Measure.quasiMeasurePreserving_snd.comp eqn.quasiMeasurePreserving
  have trans := (translateConfig_preserving (N:=n+1) S t).quasiMeasurePreserving
  have reps y := head.ae_eq_comp (orbitalSpinLift_ae S s (orbitalTranslate u y))
  apply Lp.ext
  filter_upwards [spatialTranslate_config_ae S t (insertMode S n (F y) z),
    trans.ae_eq_comp (insertMode_ae S (F y) z),insertMode_ae S (F (y-t)) (spatialTranslate S t z),
    trans.ae_eq_comp (reps y),reps (y-t),tail.ae_eq_comp (spatialTranslate_config_ae S t z)] with x hx hi hj hm hn hv
  change spatialTranslate S t (insertMode S n (F y) z) x = insertMode S n (F (y-t)) (spatialTranslate S t z) x
  change F y (translateConfig t x 0) = _ at hm
  change F (y-t) (x 0) = _ at hn
  change spatialTranslate S t z (x ∘ Fin.succ) = _ at hv
  change insertMode S n (F y) z (translateConfig t x) = _ at hi
  rw [hx,hi,hj]
  change F y (translateConfig t x 0)*z (translateConfig t x ∘ Fin.succ) = F (y-t) (x 0)*spatialTranslate S t z (x ∘ Fin.succ)
  rw [hm,hn,hv]
  change ((if (x 0).2=s then 1 else 0)*u (y-((x 0).1+t)))*_ =
    ((if (x 0).2=s then 1 else 0)*u ((y-t)-(x 0).1))*_
  congr 3; abel

/-- Removal of an electron in the orbital `u` translated by `y`, with spin `s`. -/
private def orbitalRemoval (S : Lattice) (s : Fin 2) (u : OrbitalProfile) (y : Cell) :
    (N : ℕ) → SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S (N-1)
  | 0 => 0
  | n+1 => (insertMode S n (translatedOrbital S s u y)).adjoint

private theorem removal_translated (S : Lattice) (s : Fin 2) (u : OrbitalProfile)
    (t y : Cell) {N : ℕ} (ψ : SpaceSpinL2 S N) :
    ‖orbitalRemoval S s u (y-t) N (spatialTranslate S t ψ)‖ = ‖orbitalRemoval S s u y N ψ‖ := by
  cases N with
  | zero => simp [orbitalRemoval]
  | succ n =>
    let U := spatialTranslate (N:=n) S t
    let R := orbitalRemoval S s u y (n+1)
    let A := orbitalRemoval S s u (y-t) (n+1)
    have eqn : A (spatialTranslate S t ψ) = U (R ψ) := by
      apply ext_inner_left ℂ
      intro x
      let z : SpaceSpinL2 S n := spatialTranslate S (-t) x
      have rep : x = U z := by simp [U,z,←spatialTranslate_add,spatialTranslate_zero]
      conv_lhs => rw [rep]
      conv_rhs => rw [rep]
      change inner ℂ (U z) ((insertMode S n (translatedOrbital S s u (y-t))).adjoint (spatialTranslate S t ψ)) = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ (insertMode S n (translatedOrbital S s u (y-t)) (spatialTranslate S t z)) (spatialTranslate S t ψ) = _
      rw [←translated_insertion S s u t y (n:=n) z]
      rw [(spatialTranslate S t).inner_map_map,U.inner_map_map]
      exact (ContinuousLinearMap.adjoint_inner_right _ z ψ).symm
    exact (congrArg norm eqn).trans (U.norm_map _)

private theorem annihilatorSquare_translatedOrbital (S : Lattice) (s : Fin 2) (u : OrbitalProfile) (y : Cell)
    {N : ℕ} (ψ : SpaceSpinL2 S N) :
    annihilatorSquare S (translatedOrbital S s u y) ψ = (N:ℝ)*‖orbitalRemoval S s u y N ψ‖^2 := by
  cases N <;> simp [annihilatorSquare,orbitalRemoval]

/-- The occupations of two translates of an orbital that differ by a primitive lattice vector are
equal in every Gibbs state. -/
theorem GibbsCell_orbital_primitive {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    (B : GibbsCell M β l hl) (s : Fin 2) (u : OrbitalProfile) (y t : Cell) (ht : l • t=0) :
    B.orbitalOccupation (orbitalSpinLift (Λ.supercell l hl) s (orbitalTranslate u y)) =
    B.orbitalOccupation (orbitalSpinLift (Λ.supercell l hl) s (orbitalTranslate u (y-t))) := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  have le (y t : Cell) (ht : l • t=0) :
      B.orbitalOccupation (translatedOrbital S s u y) ≤ B.orbitalOccupation (translatedOrbital S s u (y-t)) := by
    let T := orbitalRemoval S s u (y-t) N
    have h := B.translated_average_le t ht T
    change (∑' j, canonicalGibbs B.levels j * ‖orbitalRemoval S s u (y-t) N (spatialTranslate S t (B.ψ j))‖^2) ≤ _ at h
    simp_rw [removal_translated] at h
    have val (q : Cell) : B.orbitalOccupation (translatedOrbital S s u q) = (N:ℝ)*(∑' j, canonicalGibbs B.levels j * ‖orbitalRemoval S s u q N (B.ψ j)‖^2) := by
      rw [GibbsCell.orbitalOccupation,←tsum_mul_left]
      apply tsum_congr
      intro j
      rw [annihilatorSquare_translatedOrbital]
      change _ * ((N:ℝ)*_) = (N:ℝ) * (_*_)
      ring
    rw [val,val]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  exact le_antisymm (le y t ht) (by simpa using le (y-t) (-t) (by simp [ht]))

end ThermalCrystals.Spectator
