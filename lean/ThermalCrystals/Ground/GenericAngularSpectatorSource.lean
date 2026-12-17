import ThermalCrystals.Ground.GenericAngularSpectatorMaskLaplacian
import ThermalCrystals.Ground.GenericAngularSpectatorCommutator
import ThermalCrystals.Ground.GenericAngularGaugedExterior
import ThermalCrystals.Ground.GenericAngularTensorIntegrals

/-! # The physical exterior cutoff source on arbitrary supported form tests -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary GateKinetic
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private gauge_joint_mem from ThermalCrystals.Ground.GenericAngularGaugedFibre
open private add_centres_preserving from ThermalCrystals.Ground.GenericAngularGaugedProduct
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "K" => ColumnSpace' S ns
local notation "P" => Phys × Phys
local notation "volP" => (volume : Measure P)
local notation "volT" => (Measure.prod (cellMeasure S) (cellMeasure S))

/-- Commuting the actual spectator kinetic cutoff to the state in the varying
regular form contributes its signed first-order source. The Coulomb multiplier
commutes exactly, for all tag positions and all H¹ spectator tests. -/
theorem twoColumn_spectator_form_commutator (Γ : GroundCell M l hl) (hn : 2≤N)
    (green : GreenLocalRepresentative S Γ.cell.green) {g : Rep ns} (D : Derivatives S g) :
    ∀ᵐ xy ∂volT, ∀ X Y Z ζ x y, ∀ w : K, (∀ k a b, sectorMemH1 S (twoHoleSlice w k a b)) →
      let F := Γ.twoColumn hn xy
      let T := twoHoleColumnMult S g
      let C := spectatorCommutator D (Γ.twoColumnSpectatorJet hn xy)
      Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ x y (T F) w =
        Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ x y F (T w) + ⟪C,w⟫_ℂ := by
  filter_upwards [Γ.twoColumn_spectator_mask_action hn D,Γ.twoColumn_spectator_kinetic_action hn] with xy mk ok
  intro X Y Z ζ x y w hw F T C
  have tw (k a b) : sectorMemH1 S (twoHoleSlice (T w) k a b) := by
    rw [show T w=twoHoleColumnMult S g w from rfl,twoHoleSlice_mult]
    exact (D.toFirst.mult_H1 _ (hw k a b)).1
  have sk : twoHoleKineticPair (T F) w=twoHoleKineticPair F (T w)+⟪C,w⟫_ℂ := by
    rw [mk w hw,ok (T w) tw,inner_add_left]
    congr 1
    change ⟪T (Γ.twoRestKinColumn hn xy),w⟫_ℂ=⟪Γ.twoRestKinColumn hn xy,T w⟫_ℂ
    have self : T.adjoint=T := (isSelfAdjoint_twoHoleColumnMult S g).adjoint_eq
    rw [←T.adjoint_inner_right,self]
  unfold twoHoleRegularFormPair
  rw [sk,add_right_comm]
  apply congrArg (·+⟪C,w⟫_ℂ)
  apply congrArg (_+·)
  apply integral_congr_ae
  filter_upwards [twoHoleColumnMult_ae g F,twoHoleColumnMult_ae g w] with p h₁ h₂
  change _*(conj ((twoHoleColumnMult S g F) p)*w p)=_*(conj (F p)*(twoHoleColumnMult S g w) p)
  rw [h₁,h₂,map_mul,Complex.conj_ofReal]
  ring

/-- Compact chart localization and the exponential y gauge preserve the true
joint L² spectator commutator on the same Γ and the same two ordered tags. -/
theorem twoColumn_gauged_spectator_source_memLp (Γ : GroundCell M l hl) (hn : 2≤N)
    {g : Rep ns} (D : Derivatives S g) (cut : FieldTagCutoffs S) (c R : Phys) (ζ : ℝ) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let j := fun z : P => Γ.twoColumnSpectatorJet hn (X+greenProjection S z.1,Y+greenProjection S z.2)
    MemLp (fun z => (m z*cuspGauge ζ z.2) • spectatorCommutator D (j z)) 2 volP := by
  intro X Y m j
  let v := (spectatorCommutator D) ∘ Γ.twoColumnSpectatorJet hn
  have mv := (spectatorCommutator D).comp_memLp' (Γ.twoColumnSpectatorJet_memLp hn)
  have a := (twoTagChartLift_memLp S cut.b cut.d cut.sx.continuous cut.sy.continuous cut.cx cut.cy cut.ix cut.iy mv).comp_measurePreserving
    (add_centres_preserving c R)
  have loc : MemLp (fun z : P => m z • spectatorCommutator D (j z)) 2 volP := by
    apply a.ae_eq (.of_forall fun z => ?_)
    have proj : (greenProjection S (z.1+c),greenProjection S (z.2+R))=(X+greenProjection S z.1,Y+greenProjection S z.2) := by
      simp only [X,Y,greenProjection_add,add_comm]
    change m z • v (greenProjection S (z.1+c),greenProjection S (z.2+R)) = _
    rw [proj]
    rfl
  obtain ⟨B,hB⟩ := cut.cy.isBounded.subset_closedBall R
  have outside (z : P) (hz : B<‖z.2‖) : cut.η (z.2+R)=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have e := mem_closedBall.mp (hB h)
    simp [dist_eq_norm,not_le.mpr hz] at e
  apply (gauge_joint_mem ζ B loc (.of_forall fun z h => by simp [m,outside z h])).ae_eq
  exact .of_forall fun z => by dsimp only; module

/-- The physical full regular form of the padded original column on any supported
test is absolutely integrable and equals the original rest graph plus the explicit
cutoff source. The test does not have to be the value of a narrower multiplier. -/
theorem twoColumn_yGauge_source_form (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (Z ζ δ : ℝ)
    (green : GreenLocalRepresentative S Γ.cell.green) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    (w : P → K) (mw : MemLp w 2 volP)
    (hw : ∀ᵐ z ∂volP, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ (w z)) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S ns X Y δ
    let D := twoHoleSmoothDerivatives S ns X Y δ
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let xy := fun z : P => (X+greenProjection S z.1,Y+greenProjection S z.2)
    let F := fun z => Γ.twoColumn hn (xy z)
    let rest := fun z => m z • T (cuspGauge ζ z.2 • Γ.twoHoleRestGraph hn X Y Z ζ z)
    let source := fun z => (m z*cuspGauge ζ z.2) • spectatorCommutator D (Γ.twoColumnSpectatorJet hn (xy z))
    let q := fun z => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z)) (w z))
    MemLp source 2 volP ∧ Integrable (fun z => ⟪w z,source z⟫_ℂ) volP ∧ Integrable q volP ∧
      q =ᵐ[volP] fun z => ⟪w z,rest z⟫_ℂ+⟪w z,source z⟫_ℂ := by
  intro X Y T D m xy F rest source q
  have ms := Γ.twoColumn_gauged_spectator_source_memLp hn D cut c R ζ
  have is := jointPair_integrable mw ms
  have old := Γ.twoColumn_yGauge_exterior_form hn c R Z ζ δ green cut ix iy w mw hw
  have ev := ae_twoHoleChart S X Y (Γ.twoColumn_spectator_form_commutator hn green D)
  have eqn : q =ᵐ[volP] fun z => ⟪w z,rest z⟫_ℂ+⟪w z,source z⟫_ℂ := by
    filter_upwards [ev,old.1,hw] with z e v h
    have r := e X Y Z ζ z.1 z.2 (w z) h.memH1
    simp only [twoHoleColumnMult_smoothRep] at r
    change (m z*cuspGauge ζ z.2) • conj (Γ.twoHoleRegularFormPair _ green X Y Z ζ z.1 z.2 (T (F z)) (w z)) = _
    rw [r,map_add,smul_add,v,inner_conj_symm]
    congr 1
    exact (inner_smul_real_right (𝕜:=ℂ) _ _ _).symm.trans
      (congrArg (inner ℂ (w z)) (Complex.coe_smul _ _))
  exact ⟨ms,is,((old.2.1.congr old.1).add is).congr (Filter.EventuallyEq.symm eqn),eqn⟩

end GroundCell
end ThermalCrystals.Ground
