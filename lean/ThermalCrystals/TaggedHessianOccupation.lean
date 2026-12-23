module

public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.ElectronCount
public import ThermalCrystals.L2Norm

/-! # The occupation of an orbital with small support -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting

private abbrev tagSet (U : Set Cell) (i : Fin n) : Set (SectorConfig n) := {q | (q i).1 ∈ U}
private theorem measurable_tagSet {U : Set Cell} (hm : MeasurableSet U) (i : Fin n) :
    MeasurableSet (tagSet U i) := hm.preimage (measurable_fst.comp (measurable_pi_apply i))

private theorem head_restriction {S : Lattice} {n : ℕ} (f : SpinOrbital S) (hf : ‖f‖ = 1)
    {U : Set Cell} (hm : MeasurableSet U) (support : ∀ᵐ y ∂spaceSpinMeasure S, y.1 ∉ U → f y = 0)
    (u : SpaceSpinL2 S (n+1)) :
    ‖(insertMode S n f).adjoint u‖^2 ≤ ∫ x in tagSet U 0, ‖u x‖^2 ∂fermionConfigMeasure S (n+1) := by
  let W := tagSet U (0 : Fin (n+1))
  have hs : MeasurableSet W := measurable_tagSet hm 0
  let m := (Lp.memLp u).indicator hs.nullMeasurableSet
  let z := m.toLp _
  let V := insertMode S n f
  have head := Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0:Fin (n+1))).quasiMeasurePreserving
  have equal : V.adjoint u = V.adjoint z := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [head.ae support,insertMode_ae S f v,m.coeFn_toLp] with q hq hv hz
    change (q 0).1 ∉ U → f (q 0) = 0 at hq
    change ⟪V v q,u q⟫_ℂ = ⟪V v q,z q⟫_ℂ
    change z q = W.indicator u q at hz
    by_cases h : q ∈ W
    · rw [hz,indicator_of_mem h]
    · change (q 0).1 ∉ U at h
      change V v q = _ at hv
      rw [hv,hq h,zero_mul,inner_zero_left,inner_zero_left]
  have normV : ‖V.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    have nz : f ≠ 0 := by intro e; simp [e] at hf
    simp only [V,insertMode,dite_eq_right nz,hf,Complex.ofReal_one,one_smul]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  rw [equal]
  apply (pow_le_pow_left₀ (norm_nonneg _) (((V.adjoint.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right normV (norm_nonneg z))).trans_eq (one_mul _)) 2).trans
  rw [←integral_norm_sq_Lp z,←integral_indicator hs]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with q hz
  change z q = W.indicator u q at hz
  by_cases h : q ∈ W <;> simp [hz,h]

private theorem tagSet_mass_eq {S : Lattice} {n : ℕ} {U : Set Cell} (hm : MeasurableSet U)
    (z : FermionSpace S (n+1)) (i : Fin (n+1)) :
    ∫ q in tagSet U i, ‖z.val q‖^2 ∂fermionConfigMeasure S (n+1) =
    ∫ q in tagSet U 0, ‖z.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
  classical
  let σ := Equiv.swap (0 : Fin (n+1)) i
  let P := fermionConfigMeasure S (n+1)
  have h := measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have ev := fermionPerm_apply_ae σ z.val
  rw [(mem_fermionSpace _).mp z.property σ] at ev
  have signed := ev.symm.trans (Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ):ℂ) z.val)
  rw [←integral_indicator (measurable_tagSet hm i),←integral_indicator (measurable_tagSet hm 0),
    ← h.integral_comp' ((tagSet U 0).indicator (fun q => ‖z.val q‖^2))]
  apply integral_congr_ae
  filter_upwards [signed] with q hq
  change z.val (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ):ℂ)*z.val q at hq
  have mem : (q ∘ σ) ∈ tagSet U 0 ↔ q ∈ tagSet U i := by simp [tagSet,σ]
  change (tagSet U i).indicator (fun q => ‖z.val q‖^2) q = (tagSet U 0).indicator (fun q => ‖z.val q‖^2) (q ∘ σ)
  by_cases e : q ∈ tagSet U i
  · rw [indicator_of_mem e,indicator_of_mem (mem.mpr e),hq,norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sign | sign <;> simp [sign]
  · rw [indicator_of_notMem e,indicator_of_notMem (fun x => e (mem.mp x))]

/-- The occupation of a normalized orbital is at most the expected number of electrons in its
support. -/
theorem anchor_occupation_le_count (S : Lattice) {n : ℕ} (f : SpinOrbital S) (hf : ‖f‖ = 1)
    {U : Set Cell} (hm : MeasurableSet U) (support : ∀ᵐ y ∂spaceSpinMeasure S, y.1 ∉ U → f y = 0)
    (z : FermionSpace S (n+1)) :
    annihilatorSquare S f z.val ≤ ∫ q, electronCount U q * ‖z.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
  classical
  let P := fermionConfigMeasure S (n+1)
  let F (i : Fin (n+1)) := (tagSet U i).indicator (fun q => ‖z.val q‖^2)
  have hi (i) : Integrable (F i) P := ((Lp.memLp z.val).norm.integrable_sq).indicator (measurable_tagSet hm i)
  have eqn (i) : (∫ q, F i q ∂P) = ∫ q in tagSet U 0, ‖z.val q‖^2 ∂P :=
    (integral_indicator (measurable_tagSet hm _)).trans (tagSet_mass_eq hm z i)
  have repr (q : SectorConfig (n+1)) : electronCount U q * ‖z.val q‖^2 = ∑ i, F i q := by
    simp [F,tagSet,Set.indicator,electronCount,Finset.sum_ite]
  rw [show (fun q => electronCount U q * ‖z.val q‖^2) = (fun q => ∑ i, F i q) from funext repr,integral_finsetSum _ (fun i _ => hi i)]
  simp only [eqn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (head_restriction f hf hm support z.val) (by positivity)

end ThermalCrystals.Spectator
