import ThermalCrystals.SmoothGateKinetic
import ThermalCrystals.GibbsChamberWedge

/-! # The physical fermion projection commutes with the kinetic operator

The existing signed chamber average for the empty chamber is the ordinary
orthogonal projection onto alternating functions. Each relabeling preserves
the physical sum of kinetic symbols, so the projection preserves the H²
graph and commutes with its operator.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
variable {S : Lattice} {N : ℕ}
private instance (S : Lattice) (N : ℕ) : CompleteSpace (FermionSpace S N) :=
  (fermionSpace_isClosed S N).completeSpace_coe

private abbrev signC (σ : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- The signed permutation average agrees with the actual Hilbert projection. -/
theorem fermionProjection_eq_wedge (S : Lattice) (u : SpaceSpinL2 S N) :
    ((FermionSpace S N).orthogonalProjectionOnto u).val = chamberWedge S ∅ u := by
  classical
  let W : FermionSpace S N := ⟨chamberWedge S ∅ u, chamberWedge_fermionic S ∅ u⟩
  have eqn : (FermionSpace S N).orthogonalProjectionOnto u = W := by
    apply ext_inner_left ℂ
    intro z
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner ℂ z.val u = inner ℂ z.val (chamberWedge S ∅ u)
    have single (σ : Equiv.Perm (Fin N)) : inner ℂ z.val (signC σ • fermionPerm S σ u) = inner ℂ z.val u := by
      have h := fermionPerm_unitary σ z.val u
      rw [(mem_fermionSpace _).mp z.property σ, inner_smul_left] at h
      rw [inner_smul_right]
      simpa only [signC,map_intCast] using h
    have card : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [chamberWedge, chamberStabilizer, Finset.notMem_empty, iff_self, implies_true,
      Finset.filter_true_of_mem, Finset.card_univ, inner_smul_right, inner_sum]
    change _ = _ * ∑ σ : Equiv.Perm (Fin N), signC σ * inner ℂ z.val (fermionPerm S σ u)
    have each (σ : Equiv.Perm (Fin N)) : signC σ * inner ℂ z.val (fermionPerm S σ u) = inner ℂ z.val u := by
      simpa only [inner_smul_right] using single σ
    simp [each,nsmul_eq_mul,card]
  exact congrArg Subtype.val eqn

private lemma kinetic_perm_coeff (σ : Equiv.Perm (Fin N)) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (s : SectorSpin N) (k : SectorFreq N) :
    sectorCoeff S (fermionPerm S σ (sectorKinOp S u hu)) s k =
      (sectorSymbol S k : ℂ) * sectorCoeff S (fermionPerm S σ u) s k := by
  obtain ⟨s,rfl⟩ := (sectorRelabel σ).surjective s
  obtain ⟨k,rfl⟩ := (sectorRelabel σ).surjective k
  have eqk : sectorSymbol S (sectorRelabel σ k) = sectorSymbol S k :=
    Fintype.sum_equiv σ.symm _ _ (by simp [sectorRelabel])
  simp only [sectorCoeff, ← sectorMode_perm, fermionPerm_unitary, eqk]
  exact sectorCoeff_kinOp S u hu s k

theorem fermionProjection_graph (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    let P := (FermionSpace S N).orthogonalProjectionOnto
    ∃ d : sectorMemH2 S (P u).val, sectorKinOp S (P u).val d = (P (sectorKinOp S u hu)).val := by
  intro P
  change ∃ d : sectorMemH2 S (((FermionSpace S N).orthogonalProjectionOnto u).val), _ = _
  rw [fermionProjection_eq_wedge, fermionProjection_eq_wedge]
  apply GateKinetic.graph_of_coeff
  intro s k
  change (innerSL ℂ (sectorMode S s k)) (_ • ∑ σ, signC σ • fermionPerm S σ (sectorKinOp S u hu)) =
    (sectorSymbol S k : ℂ) * (innerSL ℂ (sectorMode S s k)) (_ • ∑ σ, signC σ • fermionPerm S σ u)
  simp only [map_smul,map_sum,smul_eq_mul,innerSL_apply_apply]
  change _ * (∑ σ : Equiv.Perm (Fin N), signC σ * sectorCoeff S (fermionPerm S σ (sectorKinOp S u hu)) s k) =
    _ * (_ * ∑ σ : Equiv.Perm (Fin N), signC σ * sectorCoeff S (fermionPerm S σ u) s k)
  simp only [kinetic_perm_coeff]
  rw [mul_left_comm (sectorSymbol S k : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

end ThermalCrystals.PhysicalSpectator
