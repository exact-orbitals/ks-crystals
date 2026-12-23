module

public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.SpectatorLocalOrbitalFrame

/-! # The occupation of plane waves is bounded by that of translated orbitals -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator

private theorem removal_coeff {S : Lattice} {n : ℕ} (ψ : SpaceSpinL2 S (n+1))
    (f : Lp ℂ 2 (spaceSpinMeasure S)) (p : SectorIndex n) :
    ‖sectorCoeff S ((insertMode S n f).adjoint ψ) p.1 p.2‖ =
    ‖inner ℂ ψ (insertMode S n f (sectorMode S p.1 p.2))‖ := by
  rw [sectorCoeff, ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]

/-- If the normalized Fourier coefficients of `u` satisfy `|û(-k)|² ≥ c` for `k ∈ P`, then `c`
times the occupation of the plane waves in `P` is at most the integral of the occupation over the
translates of `u`. -/
theorem orbital_frame_row (S : Lattice) {n : ℕ} (ψ : SpaceSpinL2 S (n+1))
    (s : Fin 2) (u : OrbitalProfile) (P : Finset (Fin 3 → ℤ)) {c : ℝ}
    (lower : ∀ k ∈ P, c ≤ ‖coeff u (-k)/constantOrbitalValue S‖^2) :
    ∑ k ∈ P, c * ‖(insertMode S n (planeWaveMode S s k)).adjoint ψ‖^2 ≤
    ∫ y, ‖(insertMode S n (orbitalSpinLift S s (orbitalTranslate u y))).adjoint ψ‖^2 ∂μcell := by
  classical
  let A k := (insertMode S n (planeWaveMode S s k)).adjoint ψ
  let B y := (insertMode S n (orbitalSpinLift S s (orbitalTranslate u y))).adjoint ψ
  let F (p : SectorIndex n) y := ‖sectorCoeff S (B y) p.1 p.2‖^2
  have cont : Continuous B := continuous_orbital_removal ψ s u
  have hF p : Continuous (F p) :=
    ((innerSL ℂ (sectorMode S p.1 p.2)).continuous.comp cont).norm.pow 2
  have tail (p : SectorIndex n) : ∑ k ∈ P, c*‖sectorCoeff S (A k) p.1 p.2‖^2 ≤ ∫ y, F p y ∂μcell := by
    let z := sectorMode S p.1 p.2
    calc
      _ ≤ ∑ k ∈ P, ‖(coeff u (-k)/constantOrbitalValue S)*inner ℂ ψ (insertMode S n (planeWaveMode S s k) z)‖^2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul,mul_pow]
        simpa only [A,removal_coeff ψ _ p,z] using
          mul_le_mul_of_nonneg_right (lower k hk) (sq_nonneg ‖inner ℂ ψ (insertMode S n (planeWaveMode S s k) z)‖)
      _ ≤ _ := (orbital_frame_one_tail S ψ z s u P).trans_eq (integral_congr_ae (ae_of_all _ fun y =>
        congrArg (·^2) (removal_coeff ψ (orbitalSpinLift S s (orbitalTranslate u y)) p).symm))
  have tails := hasSum_sum (s:=P) (fun k _ => (hasSum_norm_sectorCoeff_sq _ (A k)).mul_left c)
  apply le_of_tendsto tails
  apply Eventually.of_forall
  intro T
  calc
    _ ≤ ∑ p ∈ T, ∫ y, F p y ∂μcell := Finset.sum_le_sum (fun p _ => tail p)
    _ = ∫ y, ∑ p ∈ T, F p y ∂μcell := (integral_finsetSum T (fun p _ =>
      (hF p).integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _))).symm
    _ ≤ _ := by
      apply integral_mono
      · exact integrable_finsetSum _ (fun p _ => (hF p).integrable_of_hasCompactSupport (.of_compactSpace _))
      · exact (cont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      · intro y
        have mass := hasSum_norm_sectorCoeff_sq _ (B y)
        exact (mass.summable.sum_le_tsum T (fun p _ => sq_nonneg _)).trans_eq mass.tsum_eq

end ThermalCrystals.Spectator
