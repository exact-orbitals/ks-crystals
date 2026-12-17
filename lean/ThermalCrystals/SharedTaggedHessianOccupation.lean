import ThermalCrystals.PhysicalSpectatorGibbsReadout
import ThermalCrystals.GibbsCountMoment

/-! The occupation of an anchor supported in a spatial collar is charged to
the actual physical number in that collar. Disjoint collars therefore cost
the tag count, independently of the number of electrons in the supercell. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Tag := Cell × Fin 2
private abbrev Cfg (n : ℕ) := Fin n → Tag
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

private theorem norm_mass {S : Lattice} {n : ℕ} (u : SpaceSpinL2 S n) :
    (∫ x, ‖u x‖^2 ∂fermionConfigMeasure S n) = ‖u‖^2 := by
  calc
    _ = ∫ x, (inner ℂ (u x) (u x)).re ∂fermionConfigMeasure S n :=
      integral_congr_ae (ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜:=ℂ) (u x)).symm)
    _ = (inner ℂ u u).re := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
    _ = _ := inner_self_eq_norm_sq (𝕜:=ℂ) u

private abbrev slot (U : Set Cell) (i : Fin n) : Set (Cfg n) := {q | (q i).1 ∈ U}
private theorem measurable_slot {U : Set Cell} (hm : MeasurableSet U) (i : Fin n) :
    MeasurableSet (slot U i) := hm.preimage (measurable_fst.comp (measurable_pi_apply i))

private theorem head_restriction {S : Lattice} {n : ℕ} (f : Mode S) (hf : ‖f‖ = 1)
    {U : Set Cell} (hm : MeasurableSet U) (support : ∀ᵐ y ∂spaceSpinMeasure S, y.1 ∉ U → f y = 0)
    (u : SpaceSpinL2 S (n+1)) :
    ‖(insertMode S n f).adjoint u‖^2 ≤ ∫ x in slot U 0, ‖u x‖^2 ∂fermionConfigMeasure S (n+1) := by
  let W := slot U (0 : Fin (n+1))
  have hs : MeasurableSet W := measurable_slot hm 0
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
  rw [←norm_mass z,←integral_indicator hs]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with q hz
  change z q = W.indicator u q at hz
  by_cases h : q ∈ W <;> simp [hz,h]

private theorem slot_mass_eq {S : Lattice} {n : ℕ} {U : Set Cell} (hm : MeasurableSet U)
    (z : FermionSpace S (n+1)) (i : Fin (n+1)) :
    ∫ q in slot U i, ‖z.val q‖^2 ∂fermionConfigMeasure S (n+1) =
    ∫ q in slot U 0, ‖z.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
  classical
  let σ := Equiv.swap (0 : Fin (n+1)) i
  let P := fermionConfigMeasure S (n+1)
  have h := measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have ev := fermionPerm_apply_ae σ z.val
  rw [(mem_fermionSpace _).mp z.property σ] at ev
  have signed := ev.symm.trans (Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ):ℂ) z.val)
  rw [←integral_indicator (measurable_slot hm i),←integral_indicator (measurable_slot hm 0),
    ← h.integral_comp' ((slot U 0).indicator (fun q => ‖z.val q‖^2))]
  apply integral_congr_ae
  filter_upwards [signed] with q hq
  change z.val (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ):ℂ)*z.val q at hq
  have mem : (q ∘ σ) ∈ slot U 0 ↔ q ∈ slot U i := by simp [slot,σ]
  change (slot U i).indicator (fun q => ‖z.val q‖^2) q = (slot U 0).indicator (fun q => ‖z.val q‖^2) (q ∘ σ)
  by_cases e : q ∈ slot U i
  · rw [indicator_of_mem e,indicator_of_mem (mem.mpr e),hq,norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sign | sign <;> simp [sign]
  · rw [indicator_of_notMem e,indicator_of_notMem (fun x => e (mem.mp x))]

/-- Charge an occupied normalized mode to its support. The factor identifying
one tagged adjoint with the fermionic annihilator is its physical particle
count. This applies equally to polarized or unrestricted states. -/
theorem anchor_occupation_le_count (S : Lattice) {n : ℕ} (f : Mode S) (hf : ‖f‖ = 1)
    {U : Set Cell} (hm : MeasurableSet U) (support : ∀ᵐ y ∂spaceSpinMeasure S, y.1 ∉ U → f y = 0)
    (z : FermionSpace S (n+1)) :
    annihilatorSquare S f z.val ≤ ∫ q, taggedCount U q * ‖z.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
  classical
  let P := fermionConfigMeasure S (n+1)
  let F (i : Fin (n+1)) := (slot U i).indicator (fun q => ‖z.val q‖^2)
  have hi (i) : Integrable (F i) P := ((Lp.memLp z.val).norm.integrable_sq).indicator (measurable_slot hm i)
  have eqn (i) : (∫ q, F i q ∂P) = ∫ q in slot U 0, ‖z.val q‖^2 ∂P :=
    (integral_indicator (measurable_slot hm _)).trans (slot_mass_eq hm z i)
  have repr (q : Cfg (n+1)) : taggedCount U q * ‖z.val q‖^2 = ∑ i, F i q := by
    simp [F,slot,Set.indicator,taggedCount,regionTagCount,Finset.sum_ite]
  rw [show (fun q => taggedCount U q * ‖z.val q‖^2) = (fun q => ∑ i, F i q) from funext repr,integral_finsetSum _ (fun i _ => hi i)]
  simp only [eqn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (head_restriction f hf hm support z.val) (by positivity)

end ThermalCrystals.PhysicalSpectator
