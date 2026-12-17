import ThermalCrystals.PhysicalSpectatorW2Base
import ThermalCrystals.PhysicalSpectatorLocalDonorKinetic
import ThermalCrystals.PhysicalSpectatorSwapContraction
import ThermalCrystals.PhysicalSpectatorGibbsReadout

/-! Physical spin-momentum occupations are exactly the tagged rows of the
full many-body Fourier distribution of the specified ket. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator

/-- Squared plane-wave removal has the full spectator Parseval sum. -/
theorem fourier_removal_hasSum (S : Lattice) {n : ℕ} (ψ : SpaceSpinL2 S (n+1))
    (s : Fin 2) (k : Fin 3 → ℤ) :
    HasSum (fun p : TaggedFrequency n => ‖sectorCoeff S ψ (Fin.cons s p.1) (Fin.cons k p.2)‖^2)
      (‖(insertMode S n (planeWaveMode S s k)).adjoint ψ‖^2) := by
  let z := (insertMode S n (planeWaveMode S s k)).adjoint ψ
  have form (p : TaggedFrequency n) :
      sectorCoeff S ψ (Fin.cons s p.1) (Fin.cons k p.2) = sectorCoeff S z p.1 p.2 := by
    unfold sectorCoeff
    rw [sectorMode_eq_insert_planeWave]
    simp only [Fin.cons_zero, Fin.cons_comp_succ]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  convert Complex.hasSum_re (sector_parseval S z z) using 1
  · funext p
    rw [form,Complex.conj_mul']; simp [←Complex.ofReal_pow]
  · simp [z,inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]

/-- Split a Fourier spin and momentum label into the first physical electron
and the remaining ordered configuration, without any particle-number factor. -/
def headTailFrequency (n : ℕ) :
    (Fin 2 × (Fin 3 → ℤ)) × TaggedFrequency n ≃ TaggedFrequency (n+1) where
  toFun a := (Fin.cons a.1.1 a.2.1, Fin.cons a.1.2 a.2.2)
  invFun p := ((p.1 0,p.2 0),(p.1 ∘ Fin.succ,p.2 ∘ Fin.succ))
  left_inv := by rintro ⟨⟨s,k⟩,⟨t,m⟩⟩; simp [Fin.cons_comp_succ]
  right_inv := by rintro ⟨s,k⟩; exact Prod.ext (Fin.cons_self_tail s) (Fin.cons_self_tail k)

/-- Exact disintegration of the full ket's norm into all first-tag
annihilator Fourier rows, with the complete spectator columns. -/
theorem hasSum_head_removal (S : Lattice) {n : ℕ} (ψ : SpaceSpinL2 S (n+1)) :
    HasSum (fun p : Fin 2 × (Fin 3 → ℤ) => ‖(insertMode S n (planeWaveMode S p.1 p.2)).adjoint ψ‖^2) (‖ψ‖^2) := by
  have full := (headTailFrequency n).hasSum_iff.mpr (donor_coeff_mass ψ)
  exact full.prod_fiberwise (fun h => fourier_removal_hasSum S ψ h.1 h.2)

/-- Coefficient mass at a relabelling is unchanged for the actual fermion
space ket, including for every permitted spin sector. -/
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

end ThermalCrystals.PhysicalSpectator
