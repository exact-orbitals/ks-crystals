import ThermalCrystals.PhysicalSpectatorW2Base
import ThermalCrystals.PhysicalSpectatorLocalDonorFourier
import ThermalCrystals.PhysicalSpectatorLocalDonorPlaneWaves
import ThermalCrystals.Rellich

/-! Bessel's inequality in the packet centre for an actual fermion-removal
column and an arbitrary normalized physical spectator ket. -/
noncomputable section
open MeasureTheory Filter NormedSpace
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

private theorem insertion_norm (S : Lattice) {n : ℕ} (f : Mode S) (z : SpaceSpinL2 S n) :
    ‖insertMode S n f z‖ ≤ ‖f‖*‖z‖ := by
  have h := congrArg Complex.re (insertMode_inner S f f z z)
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hh : ‖insertMode S n f z‖^2 = ‖f‖^2 * ‖z‖^2 := by
    exact_mod_cast h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,hh]

private def insertionMap (S : Lattice) (n : ℕ) :
    Mode S →L[ℂ] (SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S (n+1)) := by
  let T : Mode S →ₗ[ℂ] (SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S (n+1)) := {
    toFun := insertMode S n, map_add' := insertMode_add, map_smul' := insertMode_smul }
  apply T.mkContinuous 1
  intro f
  change ‖insertMode S n f‖ ≤ 1*‖f‖
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (insertion_norm S f)

theorem continuous_packet_removal {S : Lattice} {n : ℕ} (ψ : SpaceSpinL2 S (n+1)) (s : Fin 2) (u : DonorProfile) :
    Continuous (fun y => (insertMode S n (donorSpinLift S s (donorTranslate u y))).adjoint ψ) := by
  let inOp := ((insertionMap S n).comp (donorSpinLift S s))
  have h : Continuous (fun y => (inOp (donorTranslate u y)).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp (inOp.continuous.comp (continuous_donorTranslate u))
  exact h.clm_apply continuous_const

private def insertAtTail (S : Lattice) {n : ℕ} (z : SpaceSpinL2 S n) :
    Mode S →L[ℂ] SpaceSpinL2 S (n+1) := by
  let T : Mode S →ₗ[ℂ] SpaceSpinL2 S (n+1) := {
    toFun := fun f => insertMode S n f z
    map_add' := fun f g => by rw [insertMode_add]; rfl
    map_smul' := fun c f => by rw [insertMode_smul]; rfl }
  apply T.mkContinuous ‖z‖
  intro f
  exact (insertion_norm S f z).trans_eq (mul_comm _ _)

/-- Summing over an arbitrary finite part of one spin row costs at most
the packet-centre integral of the actual removal matrix element. -/
theorem donor_frame_one_tail (S : Lattice) {n : ℕ} (ψ : SpaceSpinL2 S (n+1)) (z : SpaceSpinL2 S n)
    (s : Fin 2) (u : DonorProfile) (P : Finset (Fin 3 → ℤ)) :
    ∑ k ∈ P, ‖(coeff u (-k)/constantOrbitalValue S) *
      inner ℂ ψ (insertMode S n (planeWaveMode S s k) z)‖^2 ≤
    ∫ y, ‖inner ℂ ψ (insertMode S n (donorSpinLift S s (donorTranslate u y)) z)‖^2 ∂μcell := by
  let T := (innerSL ℂ ψ).comp (insertAtTail S z)
  let F y := donorSpinLift S s (donorTranslate u y)
  have cont : Continuous F := (donorSpinLift S s).continuous.comp (continuous_donorTranslate u)
  have coeffs k : coeff (fun y => T (F y)) (-k) = (coeff u (-k)/constantOrbitalValue S) *
      inner ℂ ψ (insertMode S n (planeWaveMode S s k) z) := by
    have int : Integrable (fun y => UnitAddTorus.mFourier k y • F y) μcell := ((UnitAddTorus.mFourier k).continuous.smul cont).integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _)
    rw [coeff,neg_neg]
    change (∫ y, UnitAddTorus.mFourier k y • T (F y) ∂μcell) = _
    simp_rw [←T.map_smul]
    rw [T.integral_comp_comm int]
    change T (∫ y, UnitAddTorus.mFourier k y • donorSpinLift S s (donorTranslate u y) ∂μcell) = _
    rw [donorSpinLift_projection,T.map_smul]
    rfl
  have hs := parseval ((T.continuous.comp cont).memLp_of_hasCompactSupport (.of_compactSpace _) (p:=2) (μ:=μcell))
  have reindexed := (Equiv.neg (Fin 3 → ℤ)).hasSum_iff.mpr hs
  have sub := (reindexed.summable.sum_le_tsum P (fun i _ => sq_nonneg _)).trans_eq reindexed.tsum_eq
  change ∑ i ∈ P, ‖coeff (fun y => T (F y)) (-i)‖^2 ≤ ∫ y, ‖T (F y)‖^2 ∂μcell at sub
  have value y : T (F y) = inner ℂ ψ (insertMode S n (donorSpinLift S s (donorTranslate u y)) z) := rfl
  simp only [coeffs] at sub
  simpa only [value] using sub

end ThermalCrystals.PhysicalSpectator
