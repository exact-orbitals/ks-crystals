import ThermalCrystals.Ground.TwoHoleInsertionKinetic
import ThermalCrystals.SharedCountCalibratedForm

/-! # Insertion of spin orbitals on the whole H¹ form domain -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

variable {S : Lattice} {n : ℕ}

/-- Labelled insertion preserves the kinetic form domain in every particle sector, including
the empty spectator sector. No support or independently chosen test domain is needed. -/
theorem memH1_insertMode (f : OneMode S) (hf : sectorMemH1 S (oneElectron S f))
    (u : SpaceSpinL2 S n) (hu : sectorMemH1 S u) :
    sectorMemH1 S (insertMode S n f u) := by
  intro s
  let A (k : Fin 3 → ℤ) := (1+2*S.kin 0 k) *
    ‖sectorCoeff S (oneElectron S f) (fun _ => s 0) (fun _ => k)‖^2
  let B (k : SectorFreq n) := (1+2*sectorSymbol S k) * ‖sectorCoeff S u (s ∘ Fin.succ) k‖^2
  have ha : Summable A := by
    have inj : Function.Injective (fun k : Fin 3 → ℤ => fun _ : Fin 1 => k) :=
      fun _ _ h => congrFun h 0
    simpa only [A, Function.comp_def, sectorSymbol, Fin.sum_univ_one] using
      (hf (fun _ => s 0)).comp_injective inj
  have hb : Summable B := hu (s ∘ Fin.succ)
  have hn (k : Fin 3 → ℤ) : 0 ≤ S.kin 0 k := by unfold Lattice.kin; positivity
  have hn' (k : SectorFreq n) := sectorSymbol_nonneg S k
  have hprod := ha.mul_of_nonneg hb
    (fun k => mul_nonneg (by linarith [hn k]) (sq_nonneg _))
    (fun k => mul_nonneg (by linarith [hn' k]) (sq_nonneg _))
  let split (k : SectorFreq (n+1)) : (Fin 3 → ℤ) × SectorFreq n := (k 0,k ∘ Fin.succ)
  have injective : Function.Injective split := by
    intro k l he
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.fst he
    | succ j => exact congrFun (congrArg Prod.snd he) j
  have hmaj : Summable fun k : SectorFreq (n+1) => A (k 0) * B (k ∘ Fin.succ) := by
    simpa only [Function.comp_def, split] using hprod.comp_injective injective
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by linarith [sectorSymbol_nonneg S k])
      (sq_nonneg _)) _ hmaj
  intro k
  have hs : sectorSymbol S k = S.kin 0 (k 0) + sectorSymbol S (k ∘ Fin.succ) := by
    simp [sectorSymbol, Fin.sum_univ_succ]
  simp only [insertMode_coeff, norm_mul, mul_pow, A, B, hs]
  have h := mul_nonneg (hn (k 0)) (hn' (k ∘ Fin.succ))
  have bound : 1+2*(S.kin 0 (k 0) + sectorSymbol S (k ∘ Fin.succ)) ≤
      (1+2*S.kin 0 (k 0))*(1+2*sectorSymbol S (k ∘ Fin.succ)) := by nlinarith
  calc _ ≤ _ := mul_le_mul_of_nonneg_right bound (mul_nonneg (sq_nonneg _) (sq_nonneg _))
       _ = _ := by ring

private theorem memH1_sum {ι : Type*} (s : Finset ι) (v : ι → SpaceSpinL2 S n)
    (hv : ∀ i ∈ s, sectorMemH1 S (v i)) : sectorMemH1 S (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sectorMemH1, sectorCoeff]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact sectorMemH1_add' (hv i (Finset.mem_insert_self ..))
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- The normalized physical antisymmetric creation operator preserves the full H¹ form
domain. The projection is the actual signed sum over slots. -/
theorem memH1_createMode (f : OneMode S) (hf : sectorMemH1 S (oneElectron S f))
    (u : FermionSpace S n) (hu : sectorMemH1 S u.val) :
    sectorMemH1 S (createMode f u).val := by
  let P := (FermionSpace S (n+1)).orthogonalProjectionOnto
  change sectorMemH1 S ((Real.sqrt ((n:ℝ)+1) : ℂ) • (P (insertMode S n f u.val)).val)
  apply PhysicalSpectator.sectorMemH1_smul
  rw [insertion_projection_slots]
  apply PhysicalSpectator.sectorMemH1_smul
  apply memH1_sum
  intro i _
  exact PhysicalSpectator.sectorMemH1_smul _ (sectorMemH1_perm S (Equiv.swap 0 i) (memH1_insertMode f hf u.val hu))

end ThermalCrystals.Ground
