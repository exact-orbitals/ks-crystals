import ThermalCrystals.SharedTaggedHessianRemoval
import ThermalCrystals.SharedTaggedHessianVacancy

/-! Count support survives a physical annihilation. This applies directly to
a ket multiplied by a capped smooth count gate. -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

private theorem frozen_count {n : ℕ} (W : Set Cell) (y : SectorConfig n) (t : Tag) :
    taggedCount W y ≤ taggedCount W (frozenTag 0 y t) := by
  classical
  have repr {m} (q : SectorConfig m) : taggedCount W q = ∑ i, if (q i).1 ∈ W then (1:ℝ) else 0 := by
    simp [taggedCount,regionTagCount]
  simp only [repr,Fin.sum_univ_succ]
  have eqn (i : Fin n) : frozenTag 0 y t i.succ = y i := by
    simp [frozenTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp_rw [eqn]
  split <;> linarith

/-- A capped physical source remains capped after removal of any orbital. -/
theorem removal_preserves_count_cap (S : Lattice) {n : ℕ} (u : FermionSpace S (n+1))
    (f : Mode S) (W : Set Cell) {K : ℝ}
    (cap : ∀ᵐ q ∂fermionConfigMeasure S (n+1), u.val q ≠ 0 → taggedCount W q ≤ K) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ((createMode f).adjoint u).val y ≠ 0 → taggedCount W y ≤ K := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Tag) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have supp : ∀ᵐ y ∂ν, ∀ᵐ t ∂μ, u.val (frozenTag 0 y t) ≠ 0 → taggedCount W (frozenTag 0 y t) ≤ K :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).quasiMeasurePreserving.ae (he.quasiMeasurePreserving.ae cap))
  rw [createMode_adjoint_val]
  filter_upwards [supp,removeMode_ae S f u.val,
    Lp.coeFn_smul ((Real.sqrt (n+1):ℝ):ℂ) ((insertMode S n f).adjoint u.val)] with y hy hr hs
  contrapose!
  intro high
  have zero : (fun t => inner ℂ (f t) (u.val (frozenTag 0 y t))) =ᵐ[μ] 0 := by
    filter_upwards [hy] with t ht
    have h : u.val (frozenTag 0 y t) = 0 := by
      by_contra ne
      exact high.not_ge ((frozen_count W y t).trans (ht ne))
    simp [h]
  change _ = _ at hr
  rw [hs,Pi.smul_apply,hr,integral_congr_ae zero]
  simp

/-- Half the annihilation mass survives the actual averaged creation after
localizing the input ket to the cap, before any canonical averaging. -/
theorem replacement_vacancy (S : Lattice) {n J : ℕ} (u : FermionSpace S (n+2))
    (f : Mode S) (g : Fin J → Mode S) (unit : ∀ j, ‖g j‖ = 1)
    (U : Fin J → Set Cell) (meas : ∀ j, MeasurableSet (U j))
    (support : ∀ j, ∀ᵐ y ∂spaceSpinMeasure S, y.1 ∉ U j → g j y = 0)
    (W : Set Cell) (inside : ∀ j, U j ⊆ W) (separate : Pairwise fun j k => Disjoint (U j) (U k))
    {K : ℝ} (enough : 2*K ≤ J) (hJ : 0 < J)
    (cap : ∀ᵐ q ∂fermionConfigMeasure S (n+2), u.val q ≠ 0 → taggedCount W q ≤ K) :
    ‖(createMode f).adjoint u‖^2 / 2 ≤ (J:ℝ)⁻¹ * ∑ j, ‖createMode (g j) ((createMode f).adjoint u)‖^2 :=
  capped_anchor_vacancy S _ g unit U meas support W inside separate enough hJ (removal_preserves_count_cap S u f W cap)

end ThermalCrystals.PhysicalSpectator
