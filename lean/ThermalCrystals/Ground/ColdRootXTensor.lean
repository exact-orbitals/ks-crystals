import ThermalCrystals.Ground.ColdXPhysical
import ThermalCrystals.Ground.ColdXTensor
import ThermalCrystals.Ground.ColdCountData
import ThermalCrystals.Ground.ColdPhysicalLaw
import ThermalCrystals.Ground.ColdRootForm
import ThermalCrystals.Ground.PhysicalSecondTagValue

/-! # The physical root on the X window

Start with the off-axis physical equation. The X and Y chart errors
both have negative sign in the ordinary source. No form derivative
appears at this word.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q*l^3} {c R : Phys} {δ L C a D : ℝ} {B : ℕ → ℝ}
local notation "S₀" => Λ.supercell l hl
local notation "N₀" => (M.q*l^3-2)
local notation "H₀" => ColumnSpace' S₀ N₀
local notation "Z₀" => centreCharge M c
local notation "ζ₀" => centreCharge M R
variable {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {Q : RootExteriorForm E hN g c R δ C}
local notation "I₀" => Q.evaluation.restrictScalars ℝ
local notation "J₀" => physicalMask E c R δ

variable (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)

section
variable {d : ℕ}
local notation "Nₓ" => (2*d+3)
local notation "ModeSheet" => List (Fin Nₓ) → List (Fin 3) → PartialWaveSpace d × Phys → H₀

/-- The X equation for an observed root, with the observation kept fixed. -/
private def ObservedRootX {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X : E →L[ℝ] Column 3 H) (J : H →L[ℝ] H) (Ω : Set (Space n))
    (u : Column n (Column 3 H)) (source : Column 3 (Column n H)) : Prop :=
  ∀ P : Gate X, ((J).compLpL 2 (volume : Measure Phys)).comp P.observe = P.observe →
    ∀ w : energyGraph n X, energyValue X w = u →
      M1ReceiverXTensor X P.form Ω w (P.observe.compLpL 2 volume (SliceTransport.inXOrder source)) 0

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 550000 in
/-- The root law only needs the observed state to lie on the mask plateau. -/
theorem physicalRootXTensorOfFixed
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    (radial : ∀ v, ⇑(Rₓ v) =ᵐ[volume] fun x => axisPoint (twoHoleKappa Z₀ d) 0 x
      (energyValue I₀ v x) (fun j => energyGradient I₀ j v x))
    {r : ℝ} (win : CountWindows r Nₓ) (sx : tsupport (⇑win.ξ) ⊆ ball 0 L)
    (sy : tsupport (⇑win.η) ⊆ ball 0 L) (α : Cutoff Nₓ) (β : Cutoff 3)
    (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1) (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {f : PartialWaveSpace d × Phys → H₀} (mf : MemLp f 2 volume)
    (fine : f =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (s : YSeed I₀ (topZeroBox α β f)) :
    let I := I₀
    letI : InnerProductSpace ℝ (energyGraph Nₓ I) := GraphTransport.graphInner Nₓ I
    letI : CompleteSpace (energyGraph Nₓ I) := energyGraph_complete Nₓ I
    let V : energyGraph Nₓ I →L[ℝ] Column Nₓ H₀ := energyValue (n := Nₓ) I
    let X := F.varyingValue (W.radius.trans_le la) hD
    let K := tagCutEnergyMap I₀ (physicalEvaluation_injective Q) win.ξ
    let U := tagCutMap (H := H₀) win.ξ
    let cx : V.comp K = U.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I₀ win.ξ z
    let v : energyGraph 3 V :=
      transverseMask (n := 3) V K U cx s.root
    let G := chartSourceWith I₀ J₀ Rₓ ζ₀ C win.ξ s.root (Y [] [])
    ObservedRootX X J₀ (win.domain \ {0}) (seedColumn I₀ J₀ win.ξ win.η s [])
      (cutColumn win.η G - chartError V win.η v) := by
  intro I V X K U cx v G
  unfold ObservedRootX
  intro P fixed w hit
  let chart := F.varyingDomain (W.radius.trans_le la) hD
  let rootGate := physicalMaskGate Q
  let A := Classical.choose rootGate
  have cmp := Classical.choose_spec rootGate
  have rootLaw := physicalRootTensorWith (d := d) (Q := Q) W F la hD ext
    Rₓ radial A cmp α β win.ξ hx hy sx mf fine s
  have law := (Classical.choose_spec rootLaw).2
  have sym := physicalMask_symmetric E c R δ
  have loc := physicalMaskLocal F (W.radius.trans_le la) δ A cmp
  have hxResult := seedRootXTensor I₀ J₀ A (F.lp 0 Fin.elim0) chart (physicalEvaluation_injective Q)
    cmp sym loc P fixed (win.domain \ {0}) (ball 0 L)
    isOpen_ball win.ξ win.η sy s G w hit law

  exact hxResult

end


end ThermalCrystals.Ground.ColdGain
