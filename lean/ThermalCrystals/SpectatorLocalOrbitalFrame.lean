module

public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.SpectatorLocalOrbitalFourier
public import ThermalCrystals.SpectatorLocalOrbitalPlaneWaves
public import ThermalCrystals.Rellich

/-! # Bessel's inequality for the translates of an orbital -/

@[expose] public noncomputable section
open MeasureTheory Filter NormedSpace
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator

private theorem insertion_norm (S : Lattice) {n : ℕ} (f : SpinOrbital S) (z : SpaceSpinL2 S n) :
    ‖insertMode S n f z‖ ≤ ‖f‖*‖z‖ := by
  have h := congrArg Complex.re (insertMode_inner S f f z z)
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hh : ‖insertMode S n f z‖^2 = ‖f‖^2 * ‖z‖^2 := by
    exact_mod_cast h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,hh]

/-- The insertion of an electron, as a bounded linear map of the inserted orbital. -/
private def insertionMap (S : Lattice) (n : ℕ) :
    SpinOrbital S →L[ℂ] (SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S (n+1)) := by
  let T : SpinOrbital S →ₗ[ℂ] (SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S (n+1)) := {
    toFun := insertMode S n, map_add' := insertMode_add, map_smul' := insertMode_smul }
  apply T.mkContinuous 1
  intro f
  change ‖insertMode S n f‖ ≤ 1*‖f‖
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (insertion_norm S f)

theorem continuous_orbital_removal {S : Lattice} {n : ℕ} (ψ : SpaceSpinL2 S (n+1)) (s : Fin 2) (u : OrbitalProfile) :
    Continuous (fun y => (insertMode S n (orbitalSpinLift S s (orbitalTranslate u y))).adjoint ψ) := by
  let inOp := ((insertionMap S n).comp (orbitalSpinLift S s))
  have h : Continuous (fun y => (inOp (orbitalTranslate u y)).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp (inOp.continuous.comp (continuous_orbitalTranslate u))
  exact h.clm_apply continuous_const

/-- The insertion of an electron into a fixed state, as a bounded linear map of the inserted
orbital. -/
private def insertAtTail (S : Lattice) {n : ℕ} (z : SpaceSpinL2 S n) :
    SpinOrbital S →L[ℂ] SpaceSpinL2 S (n+1) := by
  let T : SpinOrbital S →ₗ[ℂ] SpaceSpinL2 S (n+1) := {
    toFun := fun f => insertMode S n f z
    map_add' := fun f g => by rw [insertMode_add]; rfl
    map_smul' := fun c f => by rw [insertMode_smul]; rfl }
  apply T.mkContinuous ‖z‖
  intro f
  exact (insertion_norm S f z).trans_eq (mul_comm _ _)

/-- For a product with a fixed state `z` of the other electrons, the squared overlaps with
finitely many plane waves, weighted by the Fourier coefficients of `u`, add up to at most the
integral over the translates of `u`. -/
theorem orbital_frame_one_tail (S : Lattice) {n : ℕ} (ψ : SpaceSpinL2 S (n+1)) (z : SpaceSpinL2 S n)
    (s : Fin 2) (u : OrbitalProfile) (P : Finset (Fin 3 → ℤ)) :
    ∑ k ∈ P, ‖(coeff u (-k)/constantOrbitalValue S) *
      inner ℂ ψ (insertMode S n (planeWaveMode S s k) z)‖^2 ≤
    ∫ y, ‖inner ℂ ψ (insertMode S n (orbitalSpinLift S s (orbitalTranslate u y)) z)‖^2 ∂μcell := by
  let T := (innerSL ℂ ψ).comp (insertAtTail S z)
  let F y := orbitalSpinLift S s (orbitalTranslate u y)
  have cont : Continuous F := (orbitalSpinLift S s).continuous.comp (continuous_orbitalTranslate u)
  have coeffs k : coeff (fun y => T (F y)) (-k) = (coeff u (-k)/constantOrbitalValue S) *
      inner ℂ ψ (insertMode S n (planeWaveMode S s k) z) := by
    have int : Integrable (fun y => UnitAddTorus.mFourier k y • F y) μcell := ((UnitAddTorus.mFourier k).continuous.smul cont).integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _)
    rw [coeff,neg_neg]
    change (∫ y, UnitAddTorus.mFourier k y • T (F y) ∂μcell) = _
    simp_rw [←T.map_smul]
    rw [T.integral_comp_comm int]
    change T (∫ y, UnitAddTorus.mFourier k y • orbitalSpinLift S s (orbitalTranslate u y) ∂μcell) = _
    rw [orbitalSpinLift_projection,T.map_smul]
    rfl
  have hs := parseval ((T.continuous.comp cont).memLp_of_hasCompactSupport (.of_compactSpace _) (p:=2) (μ:=μcell))
  have reindexed := (Equiv.neg (Fin 3 → ℤ)).hasSum_iff.mpr hs
  have sub := (reindexed.summable.sum_le_tsum P (fun i _ => sq_nonneg _)).trans_eq reindexed.tsum_eq
  change ∑ i ∈ P, ‖coeff (fun y => T (F y)) (-i)‖^2 ≤ ∫ y, ‖T (F y)‖^2 ∂μcell at sub
  have value y : T (F y) = inner ℂ ψ (insertMode S n (orbitalSpinLift S s (orbitalTranslate u y)) z) := rfl
  simp only [coeffs] at sub
  simpa only [value] using sub

end ThermalCrystals.Spectator
