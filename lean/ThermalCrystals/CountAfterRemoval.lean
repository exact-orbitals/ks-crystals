module

public import ThermalCrystals.TaggedHessianRemoval
public import ThermalCrystals.TaggedHessianVacancy

/-! # The count after removing an electron

If a wave function vanishes where a region contains more than `K` electrons, then it still does
after one electron is removed. If `2K` disjoint new orbitals are available, at most half of them
are occupied, so putting the electron into a new orbital keeps on average half of the squared
norm. -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Spectator
open Interacting
private theorem fibre_count {n : ℕ} (W : Set Cell) (y : SectorConfig n) (t : SpaceSpin) :
    electronCount W y ≤ electronCount W (placeTag 0 y t) := by
  classical
  have repr {m} (q : SectorConfig m) : electronCount W q = ∑ i, if (q i).1 ∈ W then (1:ℝ) else 0 := by
    simp [electronCount]
  simp only [repr,Fin.sum_univ_succ]
  have eqn (i : Fin n) : placeTag 0 y t i.succ = y i := by
    simp [placeTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp_rw [eqn]
  split <;> linarith

/-- Removing an electron from any orbital does not increase the count. -/
theorem removal_preserves_count_cap (S : Lattice) {n : ℕ} (u : FermionSpace S (n+1))
    (f : SpinOrbital S) (W : Set Cell) {K : ℝ}
    (cap : ∀ᵐ q ∂fermionConfigMeasure S (n+1), u.val q ≠ 0 → electronCount W q ≤ K) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ((createMode f).adjoint u).val y ≠ 0 → electronCount W y ≤ K := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have supp : ∀ᵐ y ∂ν, ∀ᵐ t ∂μ, u.val (placeTag 0 y t) ≠ 0 → electronCount W (placeTag 0 y t) ≤ K :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).quasiMeasurePreserving.ae (he.quasiMeasurePreserving.ae cap))
  rw [createMode_adjoint_val]
  filter_upwards [supp,removeMode_ae S f u.val,
    Lp.coeFn_smul ((Real.sqrt (n+1):ℝ):ℂ) ((insertMode S n f).adjoint u.val)] with y hy hr hs
  contrapose!
  intro high
  have zero : (fun t => inner ℂ (f t) (u.val (placeTag 0 y t))) =ᵐ[μ] 0 := by
    filter_upwards [hy] with t ht
    have h : u.val (placeTag 0 y t) = 0 := by
      by_contra ne
      exact high.not_ge ((fibre_count W y t).trans (ht ne))
    simp [h]
  change _ = _ at hr
  rw [hs,Pi.smul_apply,hr,integral_congr_ae zero]
  simp

/-- **Free new orbitals.** If at most `K` electrons are in `W` and there are `J ≥ 2K` new orbitals
with disjoint supports in `W`, then the mean over the new orbitals of the squared norm after the
move is at least half of the squared norm after the removal. -/
theorem replacement_vacancy (S : Lattice) {n J : ℕ} (u : FermionSpace S (n+2))
    (f : SpinOrbital S) (g : Fin J → SpinOrbital S) (unit : ∀ j, ‖g j‖ = 1)
    (U : Fin J → Set Cell) (meas : ∀ j, MeasurableSet (U j))
    (support : ∀ j, ∀ᵐ y ∂spaceSpinMeasure S, y.1 ∉ U j → g j y = 0)
    (W : Set Cell) (inside : ∀ j, U j ⊆ W) (separate : Pairwise fun j k => Disjoint (U j) (U k))
    {K : ℝ} (enough : 2*K ≤ J) (hJ : 0 < J)
    (cap : ∀ᵐ q ∂fermionConfigMeasure S (n+2), u.val q ≠ 0 → electronCount W q ≤ K) :
    ‖(createMode f).adjoint u‖^2 / 2 ≤ (J:ℝ)⁻¹ * ∑ j, ‖createMode (g j) ((createMode f).adjoint u)‖^2 :=
  capped_anchor_vacancy S _ g unit U meas support W inside separate enough hJ (removal_preserves_count_cap S u f W cap)

end ThermalCrystals.Spectator
