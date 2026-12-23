module

public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorLocalOrbitalKinetic
public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SpectatorOccupationBound

/-! # The occupation of a plane wave in terms of Fourier coefficients -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator

/-- The squared norm after the removal of electron `0` from a plane wave is the sum of the squared
Fourier coefficients with this mode for electron `0`. -/
theorem fourier_removal_hasSum (S : Lattice) {n : ℕ} (ψ : SpaceSpinL2 S (n+1))
    (s : Fin 2) (k : Fin 3 → ℤ) :
    HasSum (fun p : SectorIndex n => ‖sectorCoeff S ψ (Fin.cons s p.1) (Fin.cons k p.2)‖^2)
      (‖(insertMode S n (planeWaveMode S s k)).adjoint ψ‖^2) := by
  let z := (insertMode S n (planeWaveMode S s k)).adjoint ψ
  have form (p : SectorIndex n) :
      sectorCoeff S ψ (Fin.cons s p.1) (Fin.cons k p.2) = sectorCoeff S z p.1 p.2 := by
    unfold sectorCoeff
    rw [sectorMode_eq_insert_planeWave]
    simp only [Fin.cons_zero, Fin.cons_comp_succ]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  convert Complex.hasSum_re (sector_parseval S z z) using 1
  · funext p
    rw [form,Complex.conj_mul']; simp [←Complex.ofReal_pow]
  · simp [z,inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]

/-- A Fourier mode of `n+1` electrons is a mode of electron `0` and a mode of the others. -/
def headTailFrequency (n : ℕ) :
    (Fin 2 × (Fin 3 → ℤ)) × SectorIndex n ≃ SectorIndex (n+1) where
  toFun a := (Fin.cons a.1.1 a.2.1, Fin.cons a.1.2 a.2.2)
  invFun p := ((p.1 0,p.2 0),(p.1 ∘ Fin.succ,p.2 ∘ Fin.succ))
  left_inv := by rintro ⟨⟨s,k⟩,⟨t,m⟩⟩; simp [Fin.cons_comp_succ]
  right_inv := by rintro ⟨s,k⟩; exact Prod.ext (Fin.cons_self_tail s) (Fin.cons_self_tail k)

/-- The squared norms after the removal of electron `0` from all plane waves add up to the squared
norm of the state. -/
theorem hasSum_head_removal (S : Lattice) {n : ℕ} (ψ : SpaceSpinL2 S (n+1)) :
    HasSum (fun p : Fin 2 × (Fin 3 → ℤ) => ‖(insertMode S n (planeWaveMode S p.1 p.2)).adjoint ψ‖^2) (‖ψ‖^2) := by
  have full := (headTailFrequency n).hasSum_iff.mpr (hasSum_norm_sectorCoeff_sq _ ψ)
  exact full.prod_fiberwise (fun h => fourier_removal_hasSum S ψ h.1 h.2)

/-- The absolute value of the Fourier coefficients of an antisymmetric state is invariant under
permutations. -/
theorem coeff_relabel_norm (S : Lattice) {N : ℕ} {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N)
    (σ : Equiv.Perm (Fin N)) (s : SectorSpin N) (k : SectorFreq N) :
    ‖sectorCoeff S ψ (sectorRelabel σ s) (sectorRelabel σ k)‖ = ‖sectorCoeff S ψ s k‖ := by
  have he := fermionPerm_unitary σ (sectorMode S s k) ψ
  rw [sectorMode_perm,(mem_fermionSpace _).mp hψ σ,inner_smul_right] at he
  have hn := congrArg norm he
  rw [norm_mul] at hn
  have sign : ‖((Equiv.Perm.sign σ : ℤ):ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simpa only [sectorCoeff,sign,one_mul] using hn

end ThermalCrystals.Spectator
