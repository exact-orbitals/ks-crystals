module

public import ThermalCrystals.SpectatorMixedRemoval
public import ThermalCrystals.SectorKinetic

/-!
# Insertion, exchange and removal of electrons

Inserting electron `0` in `g`, exchanging it with electron `1` and contracting electron `0` with
`f` is the same as contracting electron `0` of the original state with `f` and inserting an
electron in `g`. The identity is checked on plane waves. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator

theorem insertMode_inner (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (v z : SpaceSpinL2 S n) :
    inner ℂ (insertMode S n f v) (insertMode S n g z) = inner ℂ f g * inner ℂ v z := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  rw [← he.integral_comp' (fun q : SpaceSpin × (Fin n → SpaceSpin) => inner ℂ (f q.1) (g q.1) * inner ℂ (v q.2) (z q.2))]
  apply integral_congr_ae
  filter_upwards [insertMode_ae S f v,insertMode_ae S g z] with q hv hz
  change inner ℂ _ _ = inner ℂ (f (q 0)) (g (q 0)) * inner ℂ (v (q ∘ Fin.succ)) (z (q ∘ Fin.succ))
  rw [hv,hz]
  simp only [RCLike.inner_apply,map_mul]
  ring

theorem remove_insert_scalar (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (z : SpaceSpinL2 S n) :
    (insertMode S n f).adjoint (insertMode S n g z) = inner ℂ f g • z := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,insertMode_inner,inner_smul_right]

/-- A plane wave of one electron with spin `s`, as a continuous function. -/
def singleWave (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) : C(SpaceSpin,ℂ) :=
  (sectorModeContinuous S (fun _ : Fin 1 => s) (fun _ => k)).comp
    ⟨fun t => fun _ => t, continuous_pi fun _ => continuous_id⟩

/-- The normalized plane wave of spin `s` and frequency `k`, as an orbital. -/
def planeWaveMode (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) : SpinOrbital S :=
  ContinuousMap.toLp (E := ℂ) 2 (spaceSpinMeasure S) ℂ (singleWave S s k)

theorem planeWaveMode_ae (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) :
    ⇑(planeWaveMode S s k) =ᵐ[spaceSpinMeasure S] fun x =>
      sectorModeValue S (fun _ : Fin 1 => s) (fun _ => k) (fun _ => x) :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (spaceSpinMeasure S) (singleWave S s k)

/-- A plane wave of `n+1` electrons is the insertion of electron `0`, in a plane wave, into a
plane wave of the others. -/
theorem sectorMode_eq_insert_planeWave (S : Lattice) {n : ℕ} (s : SectorSpin (n+1)) (k : SectorFreq (n+1)) :
    sectorMode S s k = insertMode S n (planeWaveMode S (s 0) (k 0))
      (sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ)) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving
  have tail := Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [sectorMode_apply_ae S s k,insertMode_ae S (planeWaveMode S (s 0) (k 0)) (sectorMode S _ _),
    head.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (spaceSpinMeasure S) (singleWave S (s 0) (k 0))),
    tail.ae_eq_comp (sectorMode_apply_ae S (s ∘ Fin.succ) (k ∘ Fin.succ))] with q hp hi hh ht
  change planeWaveMode S (s 0) (k 0) (q 0) =
    sectorModeValue S (fun _ : Fin 1 => s 0) (fun _ => k 0) (fun _ => q 0) at hh
  change sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) =
    sectorModeValue S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) at ht
  rw [hp,hi,hh,ht]
  simp [sectorModeValue,Fin.prod_univ_succ]

theorem swap_remove_insert (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (z : SpaceSpinL2 S (n+1)) :
    (insertMode S (n+1) f).adjoint (fermionPerm S (Equiv.swap (0 : Fin (n+2)) 1) (insertMode S (n+1) g z)) =
      insertMode S n g ((insertMode S n f).adjoint z) := by
  let A := (insertMode S (n+1) f).adjoint.comp
    ((fermionPerm S (Equiv.swap (0 : Fin (n+2)) 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (insertMode S (n+1) g))
  let B := (insertMode S n g).comp (insertMode S n f).adjoint
  have modes (s : SectorSpin (n+1)) (k : SectorFreq (n+1)) : A (sectorMode S s k) = B (sectorMode S s k) := by
    rw [sectorMode_eq_insert_planeWave S s k]
    change (insertMode S (n+1) f).adjoint (fermionPerm S _ (insertMode S (n+1) g (insertMode S n _ _))) =
      insertMode S n g ((insertMode S n f).adjoint (insertMode S n _ _))
    rw [swap_double_insert,remove_insert_scalar,remove_insert_scalar,map_smul]
  have finite (m : ℕ) : A (sectorTruncate S m z) = B (sectorTruncate S m z) := by
    simp only [sectorTruncate,map_sum,map_smul,modes]
  exact tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp (sectorTruncate_tendsto_L2 S z))
    ((B.continuous.continuousAt.tendsto.comp (sectorTruncate_tendsto_L2 S z)).congr fun m => (finite m).symm)

end ThermalCrystals.Spectator
