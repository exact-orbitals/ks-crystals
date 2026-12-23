module

public import ThermalCrystals.Ground.TwoHoleInsertionForm

/-! # Fourier form closure of the vacant-hole creation identity -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace ThermalCrystals.Ground
open Interacting Spectator

variable {S : Lattice} {n : ℕ}

private theorem kinetic_pair_limit {a b : SpaceSpinL2 S n}
    (ha : sectorMemH1 S a) (hb : sectorMemH1 S b) (v : ℕ → SpaceSpinL2 S n)
    (hlim : Tendsto v atTop (𝓝 b))
    (hdom : ∀ m s k, ‖sectorCoeff S (v m) s k‖ ≤ ‖sectorCoeff S b s k‖) :
    Tendsto (fun m => sectorKin S a (v m)) atTop (𝓝 (sectorKin S a b)) := by
  unfold sectorKin
  apply tendsto_finsetSum
  intro s _
  apply tendsto_tsum_of_dominated_convergence (sectorKin_summable S ha hb s).norm
  · intro k
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
      ((continuous_const.inner continuous_id).tendsto b |>.comp hlim))
  · refine Eventually.of_forall fun m k => ?_
    simp only [norm_mul]
    gcongr
    exact hdom m s k

private theorem kin_sum_right {ι : Type*} (I : Finset ι) (a : SpaceSpinL2 S n) (ha : sectorMemH1 S a)
    (v : ι → SpaceSpinL2 S n) (hv : ∀ i ∈ I, sectorMemH1 S (v i)) :
    sectorMemH1 S (∑ i ∈ I, v i) ∧ sectorKin S a (∑ i ∈ I, v i) = ∑ i ∈ I, sectorKin S a (v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [sectorMemH1, sectorKin, sectorCoeff]
  | insert i t hi ih =>
    have one := hv i (Finset.mem_insert_self ..)
    obtain ⟨tH,tK⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact ⟨sectorMemH1_add' one tH, (sectorKin_add_right S a _ _ ha one tH).trans (by rw [tK])⟩

/-- A Fourier truncation projected to the antisymmetric sector. -/
private def truncFermion (m : ℕ) (u : FermionSpace S n) : FermionSpace S n :=
  ⟨sectorTruncate S m u.val, (mem_fermionSpace _).mpr fun σ => by
    rw [sectorTruncate_perm, (mem_fermionSpace _).mp u.2 σ]
    simp [sectorTruncate, sectorCoeff, inner_smul_right, Finset.smul_sum, smul_smul]⟩

private theorem perm_insert_cutoff_limit (σ : Equiv.Perm (Fin (n+1))) (a : SpaceSpinL2 S (n+1))
    (ha : sectorMemH1 S a) (f : OneMode S) (hf : sectorMemH1 S (oneElectron S f))
    (u : SpaceSpinL2 S n) (hu : sectorMemH1 S u) :
    Tendsto (fun m => sectorKin S a (fermionPerm S σ (insertMode S n f (sectorTruncate S m u))))
      atTop (𝓝 (sectorKin S a (fermionPerm S σ (insertMode S n f u)))) := by
  apply kinetic_pair_limit ha (sectorMemH1_perm S σ (memH1_insertMode f hf u hu)) _
  · exact ((fermionPerm S σ).continuous.comp (insertMode S n f).continuous).continuousAt.tendsto.comp
      (sectorTruncate_tendsto_L2 S u)
  · intro m s k
    obtain ⟨s,rfl⟩ := (sectorRelabel σ).surjective s
    obtain ⟨k,rfl⟩ := (sectorRelabel σ).surjective k
    rw [sectorCoeff_perm, sectorCoeff_perm, insertMode_coeff, insertMode_coeff, sectorCoeff_truncate]
    split_ifs with h
    · simp
    · simp
      positivity

private theorem kin_create_pair (a : SpaceSpinL2 S (n+1)) (ha : sectorMemH1 S a)
    (f : OneMode S) (hf : sectorMemH1 S (oneElectron S f)) (z : FermionSpace S n)
    (hz : sectorMemH1 S z.val) :
    sectorKin S a (createMode f z).val =
    (Real.sqrt ((n:ℝ)+1) : ℂ) * (((n:ℂ)+1)⁻¹ * ∑ i : Fin (n+1),
      (((Equiv.Perm.sign (Equiv.swap 0 i) : ℤ) : ℂ) *
        sectorKin S a (fermionPerm S (Equiv.swap 0 i) (insertMode S n f z.val)))) := by
  classical
  change sectorKin S a ((Real.sqrt ((n:ℝ)+1) : ℂ) •
    ((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n f z.val)).val) = _
  rw [insertion_projection_sum, sectorKin_smul_right, sectorKin_smul_right,
    (kin_sum_right Finset.univ a ha (fun i => signedRelabel S (Equiv.swap 0 i) (insertMode S n f z.val))
      (fun i _ => Spectator.sectorMemH1_smul _ (sectorMemH1_perm S (Equiv.swap 0 i) (memH1_insertMode f hf z.val hz)))).2]
  simp only [signedRelabel, sectorKin_smul_right]

private theorem kin_create_trunc_limit (a : SpaceSpinL2 S (n+1)) (ha : sectorMemH1 S a)
    (f : OneMode S) (hf : sectorMemH1 S (oneElectron S f)) (u : FermionSpace S n)
    (hu : sectorMemH1 S u.val) :
    Tendsto (fun m => sectorKin S a (createMode f (truncFermion m u)).val) atTop
      (𝓝 (sectorKin S a (createMode f u).val)) := by
  classical
  simp_rw [kin_create_pair a ha f hf (truncFermion _ u)
    (sectorTruncate_smooth S _ u.val).memH1, kin_create_pair a ha f hf u hu]
  apply tendsto_const_nhds.mul
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.mul (perm_insert_cutoff_limit (Equiv.swap 0 i) a ha f hf u.val hu)

/-- Exact H¹ kinetic pairing for one creator in an empty hole. The first ket has
exterior support. The second spectator test ranges over the full antisymmetric H¹ domain. -/
theorem kinetic_create_of_vacancy {C : Set (Cell × Fin 2)} (f : OneMode S)
    (hf : sectorMemH2 S (oneElectron S f)) (u z : FermionSpace S n)
    (hu : sectorMemH1 S u.val) (hz : sectorMemH1 S z.val) (vac : VacantSpinHole C u)
    (supp : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    (ksupp : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → kineticOrbital S f hf p = 0) :
    sectorKin S (createMode f u).val (createMode f z).val =
      inner ℂ f (kineticOrbital S f hf) * inner ℂ u.val z.val +
      (‖f‖^2 : ℝ) * sectorKin S u.val z.val := by
  have hf' := hf.memH1
  have ha := memH1_createMode f hf' u hu
  have L := kin_create_trunc_limit _ ha f hf' z hz
  have R : Tendsto (fun m => sectorKin S u.val (sectorTruncate S m z.val)) atTop
      (𝓝 (sectorKin S u.val z.val)) := by
    apply kinetic_pair_limit hu hz _ (sectorTruncate_tendsto_L2 S z.val)
    intro m s k
    rw [sectorCoeff_truncate]
    split_ifs <;> simp
  have lim := ((tendsto_const_nhds (x := inner ℂ f (kineticOrbital S f hf))).mul
    ((tendsto_const_nhds (x := u.val)).inner (sectorTruncate_tendsto_L2 S z.val))).add
    ((tendsto_const_nhds (x := ((‖f‖^2:ℝ):ℂ))).mul R)
  apply tendsto_nhds_unique L (lim.congr fun m => ?_)
  have ht : sectorMemH2 S (truncFermion m z).val := by
    intro s
    apply summable_of_ne_finset_zero (s := sectorCutoff n m)
    intro k hk
    simp [truncFermion, sectorCoeff_truncate, hk]
  obtain ⟨H,he⟩ := inner_creator_kinOp_of_vacancy f hf u vac supp ksupp (truncFermion m z) ht
  rw [sectorKin_eq_inner_kinOp S _ _ ha H]
  rw [← sectorKin_eq_inner_kinOp S _ _ hu ht] at he
  exact he.symm

end ThermalCrystals.Ground
