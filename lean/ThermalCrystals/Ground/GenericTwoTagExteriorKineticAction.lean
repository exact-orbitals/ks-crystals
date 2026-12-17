import ThermalCrystals.Ground.GenericTwoTagExteriorColumn

/-! # The spectator kinetic graph acts on the original two-tag ground column -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private nestedSlice from ThermalCrystals.Ground.GenericTwoTagExteriorColumn
open private restKinSymbol_tagJoinTuple from ThermalCrystals.Ground.SpectatorFormSlice

private theorem nested_kin {N n : ℕ} (S : Lattice) (hN : N=n+2) {u : SpaceSpinL2 S N}
    (hu : sectorMemH2 S u) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ y ∂cellMeasure S, ∀ a b s m,
    sectorCoeff S (nestedSlice S hN (twoRestKinOp S (tagSlotFirst hN) (tagSlotSecond hN) u) x y a b) s m =
      (sectorSymbol S m : ℂ) * sectorCoeff S (nestedSlice S hN u x y a b) s m := by
  subst N
  let T := twoRestKinOp S (tagSlotFirst (n := n) rfl) (tagSlotSecond (n := n) rfl) u
  let A (m : SectorFreq (n+1)) := ((sectorSymbol S m-S.kin 0 (m 0) : ℝ):ℂ)
  have symb (σ k s m) : sectorCoeff S T (tagJoinTuple (n := n+1) rfl σ s) (tagJoinTuple rfl k m) =
      A m*sectorCoeff S u (tagJoinTuple rfl σ s) (tagJoinTuple rfl k m) := by
    change sectorCoeff S (restKinOp S (tagSlot (n := n+1) rfl) u - tagKinOp S (tagSlotSecond (n := n) rfl) u) _ _ = _
    simp only [sectorCoeff,inner_sub_right]
    change sectorCoeff S (restKinOp S _ u) _ _ - sectorCoeff S (tagKinOp S _ u) _ _ = _
    rw [sectorCoeff_restKinOp S _ hu,sectorCoeff_tagKinOp S _ hu,restKinSymbol_tagJoinTuple]
    change _ - (S.kin 0 (m 0):ℂ)*_ = _
    simp only [A,Complex.ofReal_sub,sub_mul,sectorCoeff]
  filter_upwards [ae_sectorCoeff_tagSlice S rfl A symb] with x hx
  rw [ae_all_iff]
  intro a
  apply ae_sectorCoeff_tagSlice S rfl (fun m => (sectorSymbol S m : ℂ))
  intro b k s m
  rw [hx a]
  simp [A,sectorSymbol_tagJoinTuple,tagJoinTuple]

private theorem hasSum_inner_twoHoleSlice {S : Lattice} {n : ℕ} (v w : ColumnSpace' S n) :
    HasSum (fun k => ∑ a : Fin 2,∑ b : Fin 2, inner ℂ (twoHoleSlice v k a b) (twoHoleSlice w k a b))
      (inner ℂ v w) := by
  let F (p : ColumnIndex' n) := inner ℂ (v p) (w p)
  let μ := fermionConfigMeasure S n
  let ν := (Measure.count : Measure (Fin 2)).prod μ
  let υ := (Measure.count : Measure (Fin 2)).prod ν
  have hi : Integrable F (columnMeasure' S n) := L2.integrable_inner v w
  have h := hi.integral_prod_left
  have hs : Summable (fun k : ℕ => ∫ p, F (k,p) ∂υ) := (integrable_count_iff.mp h).of_norm
  have atK (k : ℕ) : (∫ p, F (k,p) ∂υ) = ∑ a : Fin 2,∑ b : Fin 2,
      inner ℂ (twoHoleSlice v k a b) (twoHoleSlice w k a b) := by
    have hk := forall_of_count_ae hi.prod_right_ae k
    rw [integral_prod _ hk,integral_count]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha := forall_of_count_ae hk.prod_right_ae a
    rw [integral_prod _ ha,integral_count]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [twoHoleSlice_ae v k a b,twoHoleSlice_ae w k a b] with q e f
    simp only [F,e,f]
  rw [L2.inner_def]
  change HasSum _ (∫ p, F p ∂Measure.count.prod υ)
  rw [integral_prod F hi,integral_countable h]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  exact hs.hasSum.congr_fun fun k => (atK k).symm

namespace GroundCell
open private twoLevelColumn_slice from ThermalCrystals.Ground.GenericTwoTagExteriorColumn
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nspec" => N-2
local notation "μ" => cellMeasure S

/-- At almost all pairs of tags, every two-spin and level slice is in the true spectator
operator domain and its Laplacian is the corresponding slice of the original rest graph. -/
theorem twoColumn_spectator_kinOp_ae (Γ : GroundCell M l hl) (hN : 2 ≤ N) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)), ∀ k a b,
      ∃ h : sectorMemH2 S (twoHoleSlice (Γ.twoColumn hN xy) k a b),
        sectorKinOp S _ h = twoHoleSlice (Γ.twoRestKinColumn hN xy) k a b := by
  let h₂ : N = nspec+2 := by omega
  let T (k : ℕ) := twoRestKinOp S (tagSlotFirst h₂) (tagSlotSecond h₂) (Γ.cell.ψ k)
  have each (k a b s m) : ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)),
      sectorCoeff S (twoHoleSlice (Γ.twoLevelColumn hN T xy) k a b) s m =
        (sectorSymbol S m : ℂ)*sectorCoeff S (twoHoleSlice (Γ.twoLevelColumn hN Γ.cell.ψ xy) k a b) s m := by
    let C := (innerSL ℂ (sectorMode S s m)).comp (twoHoleSliceCLM S nspec k a b)
    have meas (h : ℕ → SpaceSpinL2 S N) : Measurable (fun xy => C (Γ.twoLevelColumn hN h xy)) :=
      (C.continuous.comp_stronglyMeasurable (stronglyMeasurable_curryL2 (Γ.twoLevelColumnFun_stronglyMeasurable hN h))).measurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (meas T) ((meas _).const_mul (sectorSymbol S m:ℂ)))).mpr
    filter_upwards [twoLevelColumn_slice Γ hN T,twoLevelColumn_slice Γ hN Γ.cell.ψ,
      nested_kin S h₂ (Γ.cell.graph k)] with x ht hf hk
    filter_upwards [ht,hf,hk] with y et ef ek
    change sectorCoeff S (twoHoleSlice _ k a b) s m = _ * sectorCoeff S (twoHoleSlice _ k a b) s m
    rw [et,ef]
    simp only [sectorCoeff,inner_smul_right]
    change _ * sectorCoeff S (nestedSlice S h₂ (T k) x y a b) s m =
      _ * (_ * sectorCoeff S (nestedSlice S h₂ (Γ.cell.ψ k) x y a b) s m)
    rw [ek a b s m]
    ring
  have all := ae_all_iff.mpr fun k => ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun s => ae_all_iff.mpr (each k a b s)
  filter_upwards [all] with xy e k a b
  exact GateKinetic.graph_of_coeff S _ _ (e k a b)

/-- The unmasked spectator form paired with a genuine H¹ test is the physical rest kinetic
Hilbert pairing, with all levels and both tag spins. The null set precedes the test. -/
theorem twoColumn_spectator_kinetic_action (Γ : GroundCell M l hl) (hN : 2≤N) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)), ∀ w : ColumnSpace' S nspec,
      (∀ k a b, sectorMemH1 S (twoHoleSlice w k a b)) →
      twoHoleKineticPair (Γ.twoColumn hN xy) w = inner ℂ (Γ.twoRestKinColumn hN xy) w := by
  filter_upwards [Γ.twoColumn_spectator_kinOp_ae hN] with xy hx w hw
  refine ((hasSum_inner_twoHoleSlice (Γ.twoRestKinColumn hN xy) w).congr_fun (fun k => ?_)).tsum_eq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨h,eqn⟩ := hx k a b
  rw [←sectorKin_conj,sectorKin_eq_inner_kinOp S _ _ (hw k a b) h,eqn,inner_conj_symm]

end GroundCell
end ThermalCrystals.Ground
