import ThermalCrystals.PhysicalSpectatorMixedRemoval
import ThermalCrystals.SectorKinetic

/-! # The two-tag exchange term as an actual contraction

Exchange the labeled head with the next tag between a physical insertion and
an adjoint removal. The operator on the remaining coordinates is exactly the
rank-one replacement for those tags. The proof first tests separated kets and
then uses convergence of the physical Fourier truncations.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

theorem insertMode_inner (S : Lattice) {n : ℕ} (f g : Mode S) (v z : SpaceSpinL2 S n) :
    inner ℂ (insertMode S n f v) (insertMode S n g z) = inner ℂ f g * inner ℂ v z := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  rw [← he.integral_comp' (fun q : Tag × (Fin n → Tag) => inner ℂ (f q.1) (g q.1) * inner ℂ (v q.2) (z q.2))]
  apply integral_congr_ae
  filter_upwards [insertMode_ae S f v,insertMode_ae S g z] with q hv hz
  change inner ℂ _ _ = inner ℂ (f (q 0)) (g (q 0)) * inner ℂ (v (q ∘ Fin.succ)) (z (q ∘ Fin.succ))
  rw [hv,hz]
  simp only [RCLike.inner_apply,map_mul]
  ring

theorem remove_insert_scalar (S : Lattice) {n : ℕ} (f g : Mode S) (z : SpaceSpinL2 S n) :
    (insertMode S n f).adjoint (insertMode S n g z) = inner ℂ f g • z := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,insertMode_inner,inner_smul_right]

private def singleWave (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) : C(Tag,ℂ) :=
  (sectorModeContinuous S (fun _ : Fin 1 => s) (fun _ => k)).comp
    ⟨fun t => fun _ => t, continuous_pi fun _ => continuous_id⟩

private def wave (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) : Mode S :=
  ContinuousMap.toLp (E := ℂ) 2 (spaceSpinMeasure S) ℂ (singleWave S s k)

private theorem mode_split (S : Lattice) {n : ℕ} (s : SectorSpin (n+1)) (k : SectorFreq (n+1)) :
    sectorMode S s k = insertMode S n (wave S (s 0) (k 0)) (sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ)) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving
  have tail := Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [sectorMode_apply_ae S s k,insertMode_ae S (wave S (s 0) (k 0)) (sectorMode S _ _),
    head.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (spaceSpinMeasure S) (singleWave S (s 0) (k 0))),
    tail.ae_eq_comp (sectorMode_apply_ae S (s ∘ Fin.succ) (k ∘ Fin.succ))] with q hp hi hh ht
  change wave S (s 0) (k 0) (q 0) = sectorModeValue S (fun _ : Fin 1 => s 0) (fun _ => k 0) (fun _ => q 0) at hh
  change sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) =
    sectorModeValue S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) at ht
  rw [hp,hi,hh,ht]
  simp [sectorModeValue,Fin.prod_univ_succ]

theorem swap_remove_insert (S : Lattice) {n : ℕ} (f g : Mode S) (z : SpaceSpinL2 S (n+1)) :
    (insertMode S (n+1) f).adjoint (fermionPerm S (Equiv.swap (0 : Fin (n+2)) 1) (insertMode S (n+1) g z)) =
      insertMode S n g ((insertMode S n f).adjoint z) := by
  let A := (insertMode S (n+1) f).adjoint.comp
    ((fermionPerm S (Equiv.swap (0 : Fin (n+2)) 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (insertMode S (n+1) g))
  let B := (insertMode S n g).comp (insertMode S n f).adjoint
  have modes (s : SectorSpin (n+1)) (k : SectorFreq (n+1)) : A (sectorMode S s k) = B (sectorMode S s k) := by
    rw [mode_split S s k]
    change (insertMode S (n+1) f).adjoint (fermionPerm S _ (insertMode S (n+1) g (insertMode S n _ _))) =
      insertMode S n g ((insertMode S n f).adjoint (insertMode S n _ _))
    rw [swap_double_insert,remove_insert_scalar,remove_insert_scalar,map_smul]
  have finite (m : ℕ) : A (sectorTruncate S m z) = B (sectorTruncate S m z) := by
    simp only [sectorTruncate,map_sum,map_smul,modes]
  exact tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp (sectorTruncate_tendsto_L2 S z))
    ((B.continuous.continuousAt.tendsto.comp (sectorTruncate_tendsto_L2 S z)).congr fun m => (finite m).symm)

end ThermalCrystals.PhysicalSpectator
