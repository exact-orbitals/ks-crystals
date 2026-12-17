import ThermalCrystals.Ground.GenericTwoTagExteriorOperator
import ThermalCrystals.Ground.SpectatorFormSlice

/-! # The two-tag ground column has a square-integrable spectator kinetic jet -/

noncomputable section
open MeasureTheory Set Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private slice_eq_ae from ThermalCrystals.Ground.GenericTwoTagExteriorHilbert

private def nestedSlice {N n : ℕ} (S : Lattice) (hN : N=n+2) (u : SpaceSpinL2 S N)
    (x y : Cell) (a b : Fin 2) :=
  tagSlice S (n := n) rfl (tagSlice S (n := n+1) hN u (x,a)) (y,b)

private theorem nested_coe {N n : ℕ} (S : Lattice) (hN : N=n+2) (u : SpaceSpinL2 S N) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ y ∂cellMeasure S, ∀ a b : Fin 2,
    ⇑(nestedSlice S hN u x y a b) =ᵐ[fermionConfigMeasure S n]
      fun q => u (twoTagJoin hN (((x,a),(y,b)),q)) := by
  filter_upwards [ae_tagSlice_coeFn S (n := n+1) hN u] with x hx
  rw [ae_all_iff]
  intro a
  have e := ae_tagSlice S (n := n) rfl (hx a)
  filter_upwards [e,ae_tagSlice_coeFn S (n := n) rfl (tagSlice S hN u (x,a))] with y hy tag b
  exact (tag b).trans (forall_of_count_ae (Measure.ae_ae_of_ae_prod hy) b)

private def spectatorSlot {N n : ℕ} (hN : N=n+2) (i : Fin n) : Fin N := Fin.cast hN.symm i.succ.succ

private theorem nested_grad {N n : ℕ} (S : Lattice) (hN : N=n+2) {u : SpaceSpinL2 S N}
    (hu : sectorMemH1 S u) (i : Fin n) (j : Fin 3) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ y ∂cellMeasure S, ∀ a b s m,
    sectorCoeff S (nestedSlice S hN (hardySectorGradient S u (spectatorSlot hN i) j) x y a b) s m =
      sectorGradFactor S i j m * sectorCoeff S (nestedSlice S hN u x y a b) s m := by
  subst N
  have e := ae_sectorCoeff_tagSlice S (n := n+1) rfl (fun m => sectorGradFactor S i.succ j m)
    (φ := u) (ψ := hardySectorGradient S u i.succ.succ j) (fun a k s m => by
      rw [sectorCoeff_hardySectorGradient S u hu]
      simp [sectorGradFactor,tagJoinTuple])
  filter_upwards [e] with x hx
  rw [ae_all_iff]
  intro a
  exact ae_sectorCoeff_tagSlice S (n := n) rfl (fun m => sectorGradFactor S i j m)
    (φ := tagSlice S rfl u (x,a)) (ψ := tagSlice S rfl (hardySectorGradient S u i.succ.succ j) (x,a))
    (fun b k s m => by rw [hx a]; simp [sectorGradFactor,tagJoinTuple])

private theorem nested_fermion {N n : ℕ} (S : Lattice) (hN : N=n+2) {u : SpaceSpinL2 S N}
    (hu : u ∈ FermionSpace S N) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ y ∂cellMeasure S, ∀ a b,
      nestedSlice S hN u x y a b ∈ FermionSpace S n := by
  filter_upwards [ae_tagSlice_mem_fermionSpace S (n := n+1) hN hu] with x hx
  exact ae_all_iff.mpr fun a => ae_tagSlice_mem_fermionSpace S (n := n) rfl (hx a)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nspec" => N-2
local notation "μ" => cellMeasure S

private theorem twoLevelColumn_slice (hN : 2 ≤ N) (h : ℕ → SpaceSpinL2 S N) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ k a b, twoHoleSlice (Γ.twoLevelColumn hN h (x,y)) k a b =
      (Real.sqrt (Γ.weight k*(N:ℕ)*(N-1:ℕ)) : ℂ) • nestedSlice S (n := nspec) (by omega) (h k) x y a b := by
  have em := ae_memLp_slice (Γ.twoLevelColumnFun_stronglyMeasurable hN h) (Γ.twoLevelColumnFun_lintegral_lt_top hN h)
  have es := ae_all_iff.mpr fun k => nested_coe S (n := nspec) (by omega) (h k)
  filter_upwards [Measure.ae_ae_of_ae_prod em,es] with x hx ex
  filter_upwards [hx,ae_all_iff.mpr ex] with y hy ey k a b
  apply Lp.ext
  have f : ⇑(Γ.twoLevelColumn hN h (x,y)) =ᵐ[columnMeasure' S nspec] Γ.twoLevelColumnFun hN h (x,y) :=
    coeFn_curryL2 hy
  filter_upwards [slice_eq_ae f k a b, Lp.coeFn_smul (Real.sqrt (Γ.weight k*(N:ℕ)*(N-1:ℕ)) : ℂ)
    (nestedSlice S (n := nspec) (by omega) (h k) x y a b),ey k a b] with q h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃]
  rfl

/-- The square-integrable spectral family of physical spectator derivatives after both tags
are fixed. The factor in every row is the original ground weight and ordered-pair count. -/
def twoColumnSpectatorJet (hN : 2 ≤ N) (xy : Cell × Cell) : ExteriorTagJet S nspec :=
  WithLp.toLp 2 fun o => match o with
    | none => Γ.twoColumn hN xy
    | some (i,j) => Γ.twoLevelColumn hN
      (fun k => hardySectorGradient S (Γ.cell.ψ k) (spectatorSlot (n := nspec) (by omega) i) j) xy

theorem twoColumnSpectatorJet_memLp (hN : 2 ≤ N) :
    MemLp (Γ.twoColumnSpectatorJet hN) 2 ((cellMeasure S).prod (cellMeasure S)) := by
  apply memLp_piLp_iff.mpr
  intro o
  cases o with
  | none => exact Γ.twoLevelColumn_memLp hN _
  | some t => exact Γ.twoLevelColumn_memLp hN _

private theorem jet_mem_nested (hN : 2 ≤ N) (c R : Cell) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Γ.twoColumnSpectatorJet hN (x,y) ∈ twoHoleExteriorGraph S nspec c R 0 := by
  let h₂ : N = nspec+2 := by omega
  let d (i : Fin nspec) (j : Fin 3) (k : ℕ) :=
    hardySectorGradient S (Γ.cell.ψ k) (spectatorSlot h₂ i) j
  have ferm := ae_all_iff.mpr fun k => nested_fermion S h₂ (Γ.member_fermion k)
  have der := ae_all_iff.mpr fun (i : Fin nspec) => ae_all_iff.mpr fun (j : Fin 3) =>
    ae_all_iff.mpr fun k => nested_grad S h₂ (Γ.cell.graph k).memH1 i j
  have ds := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Γ.twoLevelColumn_slice hN (d i j)
  filter_upwards [Γ.twoLevelColumn_slice hN Γ.cell.ψ,ferm,der,ds] with x hx hf hd hs
  filter_upwards [hx,ae_all_iff.mpr hf,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (hd i j))),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hs i))] with y hy ef ed es
  apply (mem_twoHoleExteriorGraph_iff ..).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k a b
    change twoHoleSlice (Γ.twoLevelColumn hN Γ.cell.ψ (x,y)) k a b ∈ _
    rw [hy]
    exact (FermionSpace S nspec).smul_mem _ (ef k a b)
  · intro i j k a b spin freq
    change sectorCoeff S (twoHoleSlice (Γ.twoLevelColumn hN (d i j) (x,y)) k a b) spin freq =
      _ * sectorCoeff S (twoHoleSlice (Γ.twoLevelColumn hN Γ.cell.ψ (x,y)) k a b) spin freq
    rw [es i j k a b,hy]
    simp only [sectorCoeff,inner_smul_right]
    change _ * sectorCoeff S (nestedSlice S h₂ _ x y a b) spin freq =
      _ * (_ * sectorCoeff S (nestedSlice S h₂ _ x y a b) spin freq)
    rw [ed i j k a b spin freq]
    ring
  · apply Lp.ext
    filter_upwards [twoHoleMask_coe S nspec c R 0 ((Γ.twoColumnSpectatorJet hN (x,y)) none)] with p hp
    simpa [twoHoleSymbol,twoHoleSupport,dist_nonneg] using hp

/-- The unmasked ground column is represented by an honest square-integrable Hilbert-valued
function on the product of the tag tori, including its complete physical spectator jet. -/
theorem exists_twoColumnSpectatorGraph (hN : 2 ≤ N) (c R : Cell) :
    ∃ q : Lp (twoHoleExteriorGraph S nspec c R 0) 2 ((cellMeasure S).prod (cellMeasure S)),
      (fun xy => (q xy).val) =ᵐ[(cellMeasure S).prod (cellMeasure S)] Γ.twoColumnSpectatorJet hN := by
  let Q := twoHoleExteriorGraph S nspec c R 0
  let e := Γ.twoColumnSpectatorJet_memLp hN
  let w := e.toLp _
  have eqn := e.coeFn_toLp
  let _ : MeasurableSpace (ExteriorTagJet S nspec) := borel _
  let _ : BorelSpace (ExteriorTagJet S nspec) := ⟨rfl⟩
  have closed : IsClosed (Q : Set (ExteriorTagJet S nspec)) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace Q)).isClosed
  have ev : ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)), w xy ∈ Q := by
    apply (Measure.ae_prod_iff_ae_ae (closed.measurableSet.preimage (Lp.stronglyMeasurable w).measurable)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod eqn,Γ.jet_mem_nested hN c R] with x ex hx
    filter_upwards [ex,hx] with y e h
    exact e ▸ h
  let P := Q.orthogonalProjectionOnto
  let pw := P.compLp w
  refine ⟨pw,?_⟩
  filter_upwards [P.coeFn_compLp w,ev,eqn] with xy hp hm he
  rw [hp]
  exact (congrArg Subtype.val (Q.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w xy,hm⟩)).trans he

end GroundCell
end ThermalCrystals.Ground
