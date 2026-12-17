import ThermalCrystals.Ground.GenericTwoTagExteriorKineticAction
import ThermalCrystals.Ground.GenericTwoTagExteriorGateTest
import ThermalCrystals.Ground.GenericTwoTagExteriorMask

/-! # The spectator kinetic commutator on the original two-tag ground column -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private hasSum_inner_twoHoleSlice from ThermalCrystals.Ground.GenericTwoTagExteriorKineticAction
variable {S : Lattice} {n : ℕ} {g : Rep n}
local notation "K" => ColumnSpace' S n

/-- On the physical spectator jet this bounded map is −(Δg)/2 times the
original column minus the contraction of the two original Cartesian gradients. -/
def spectatorCommutator (D : Derivatives S g) : ExteriorTagJet S n →L[ℂ] K :=
  let ev := fun o => (PiLp.proj 2 (fun _ : Option (Fin n × Fin 3) => K) o : ExteriorTagJet S n →L[ℂ] K)
  (-(1/2:ℂ)) • ∑ i, ∑ j,
    ((twoHoleColumnMult S (D.dd i j)).comp (ev none) +
      (2:ℂ) • (twoHoleColumnMult S (D.d i j)).comp (ev (some (i,j))))

theorem spectatorCommutator_apply (D : Derivatives S g) (v : ExteriorTagJet S n) :
    spectatorCommutator D v = (-(1/2:ℂ)) • ∑ i, ∑ j,
      (twoHoleColumnMult S (D.dd i j) (v none)+(2:ℂ) • twoHoleColumnMult S (D.d i j) (v (some (i,j)))) := by
  simp only [spectatorCommutator,smul_apply,sum_apply,
    add_apply,ContinuousLinearMap.comp_apply,PiLp.proj_apply]

private theorem spectatorCommutator_slice (D : Derivatives S g) {X Y : Cell} {δ : ℝ}
    (u : twoHoleExteriorGraph S n X Y δ) (k : ℕ) (a b : Fin 2) :
    twoHoleSlice (spectatorCommutator D u.val) k a b =
      correction S D (twoHoleSlice (u.val none) k a b) := by
  let ev := twoHoleSliceCLM S n k a b
  change ev (spectatorCommutator D u.val) = _
  rw [spectatorCommutator_apply]
  simp only [map_smul,map_sum,map_add,correction]
  apply congrArg ((-(1/2:ℂ)) • ·)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have row := twoHoleExteriorGraph_slice u k a b
  change twoHoleSlice (twoHoleColumnMult S (D.dd i j) (u.val none)) k a b +
    (2:ℂ) • twoHoleSlice (twoHoleColumnMult S (D.d i j) (u.val (some (i,j)))) k a b = _
  rw [twoHoleSlice_mult,twoHoleSlice_mult,←row.2 i j]
  rfl

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "Sₗ" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "volT" => (Measure.prod (cellMeasure Sₗ) (cellMeasure Sₗ))

/-- All original spin and level slices of the masked Γ are in the true spectator
operator domain. Their kinetic action has the explicit unsquared-test correction. -/
theorem twoColumn_spectator_mask_graph (Γ : GroundCell M l hl) (hn : 2≤N)
    {g : Rep ns} (D : Derivatives Sₗ g) :
    ∀ᵐ xy ∂volT, ∀ k a b,
      let F := Γ.twoColumn hn xy
      let T := twoHoleColumnMult Sₗ g
      let C := spectatorCommutator D (Γ.twoColumnSpectatorJet hn xy)
      ∃ h : sectorMemH2 Sₗ (twoHoleSlice (T F) k a b),
        sectorKinOp Sₗ _ h=twoHoleSlice (T (Γ.twoRestKinColumn hn xy) + C) k a b := by
  obtain ⟨u,hu⟩ := Γ.exists_twoColumnSpectatorGraph hn 0 0
  filter_upwards [hu,Γ.twoColumn_spectator_kinOp_ae hn] with xy eqn hk k a b
  intro F T C
  obtain ⟨h,kh⟩ := hk k a b
  obtain ⟨hg,kg⟩ := graph_mult Sₗ D _ h
  have top : (u xy).val none=F := congrArg (fun z : ExteriorTagJet Sₗ ns => z none) eqn
  have cor := spectatorCommutator_slice D (u xy) k a b
  rw [top,eqn] at cor
  have add (v w : ColumnSpace' Sₗ ns) : twoHoleSlice (v+w) k a b=twoHoleSlice v k a b+twoHoleSlice w k a b :=
    (twoHoleSliceCLM Sₗ ns k a b).map_add v w
  simp only [T,twoHoleSlice_mult,add]
  exact ⟨hg,by rw [kg,kh,←cor]⟩

/-- Pairing the physical masked kinetic graph with an arbitrary spectator H¹
test keeps the correction with its operator sign. The null set precedes the test. -/
theorem twoColumn_spectator_mask_action (Γ : GroundCell M l hl) (hn : 2≤N)
    {g : Rep ns} (D : Derivatives Sₗ g) :
    ∀ᵐ xy ∂volT, ∀ w : ColumnSpace' Sₗ ns, (∀ k a b, sectorMemH1 Sₗ (twoHoleSlice w k a b)) →
      let T := twoHoleColumnMult Sₗ g
      let C := spectatorCommutator D (Γ.twoColumnSpectatorJet hn xy)
      twoHoleKineticPair (T (Γ.twoColumn hn xy)) w =
        inner ℂ (T (Γ.twoRestKinColumn hn xy) + C) w := by
  filter_upwards [Γ.twoColumn_spectator_mask_graph hn D] with xy hx w hw
  intro T C
  refine ((hasSum_inner_twoHoleSlice (T (Γ.twoRestKinColumn hn xy)+C) w).congr_fun (fun k => ?_)).tsum_eq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨h,e⟩ := hx k a b
  rw [←sectorKin_conj,sectorKin_eq_inner_kinOp Sₗ _ _ (hw k a b) h,e,inner_conj_symm]

end GroundCell
end ThermalCrystals.Ground
