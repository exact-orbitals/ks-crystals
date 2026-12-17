import ThermalCrystals.Ground.PhysicalSecondTagAxis
import ThermalCrystals.Ground.PhysicalSecondTagValue
import ThermalCrystals.Ground.ColdLetterTensor
import ThermalCrystals.Ground.ColdLetterLift
import ThermalCrystals.Ground.ColdXPhysical
import ThermalCrystals.Ground.ColdXTensor
import ThermalCrystals.Ground.ColdCountData
import ThermalCrystals.Ground.ColdPhysicalYRows
import ThermalCrystals.Ground.ColdPhysicalLaw
import ThermalCrystals.Ground.ColdRootForm

/-! # The first physical letter on the intermediate X window

The same weighted root estimate pays for all three first letters.
Each tensor retains the chosen derivative of the root source and
all available X rows of its flux.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner
attribute [local instance] normPhysicalGraph

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q*l^3} {c R : Phys} {δ L C a D : ℝ} {B : ℕ → ℝ}
local notation "S₀" => Λ.supercell l hl
-- Every numeral in an index notation carries its type. An untyped numeral leaves
-- instance metavariables pending in each type that mentions the index, and
-- instance search on those types then runs without its cache.
local notation "N₀" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "H₀" => ColumnSpace' S₀ N₀
local notation "Z₀" => centreCharge M c
local notation "ζ₀" => centreCharge M R
variable {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {Q : RootExteriorForm E hN g c R δ C}
local notation "I₀" => Q.evaluation.restrictScalars ℝ
local notation "J₀" => physicalMask E c R δ
local notation "T₀" => physicalMask E c R (2*δ)

variable (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D) (hb : 0 ≤ B 1)

variable {d : ℕ}
local notation "Nₓ" => ((2:ℕ)*d+(3:ℕ))
local notation "ModeSheet" => List (Fin Nₓ) → List (Fin 3) → PartialWaveSpace d × Phys → H₀

include hb

-- The unused-variable check walks the finished proof term without sharing
-- and does not return on this term. It consumes no heartbeats.
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- One weak gradient of the root source serves all three letters.
Each punctured equation retains its actual source and the flux rows through order p. -/
theorem physicalWeightLetterTensor
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    (radial : ∀ v, ⇑(Rₓ v) =ᵐ[volume] fun x => axisPoint (twoHoleKappa Z₀ d) 0 x
      (energyValue I₀ v x) (fun j => energyGradient I₀ j v x))
    (ξ : Cutoff Nₓ) (η : Cutoff 3) (sx : tsupport (⇑ξ) ⊆ ball 0 L) (sy : tsupport (⇑η) ⊆ ball 0 L)
    (α : Cutoff Nₓ) (β : Cutoff 3) (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1)
    (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {f : PartialWaveSpace d × Phys → H₀} (mf : MemLp f 2 volume)
    (fine : f =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (s : YSeed I₀ (topZeroBox α β f)) :
    letI : InnerProductSpace ℝ (energyGraph Nₓ I₀) := GraphTransport.graphInner Nₓ I₀
    letI : CompleteSpace (energyGraph Nₓ I₀) := energyGraph_complete Nₓ I₀
    let V := energyValue (n := Nₓ) I₀
    let X := F.varyingValue (W.radius.trans_le la) hD
    let K := tagCutEnergyMap I₀ (physicalEvaluation_injective Q) ξ
    let U := tagCutMap (H := H₀) ξ
    let cx : V.comp K = U.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I₀ ξ z
    let cut := transverseMask (n := 3) V K U cx
    let G := chartSourceWith I₀ J₀ Rₓ ζ₀ C ξ s.root (Y [] [])
    ∀ (P : Gate X) {A : H₀ →L[ℝ] H₀} (lift : PhysicalLift F J₀ T₀ A P.observe),
    ∀ {b : List (Fin Nₓ) → ℝ} {p : ℕ} (Ω : Set (PartialWaveSpace d)),
      LowerColumn I₀ (P.observe.compLpL 2 volume (seedColumn I₀ J₀ ξ η s [])) b p →
    ∃ dG : Fin 3 → Column 3 (Column Nₓ H₀), HasHilbertWeakGradientN G (fun j => dG j) ∧
      ∀ (k : Fin 3) (w : energyGraph Nₓ X), energyValue X w = seedColumn I₀ J₀ ξ η s [k] →
      LetterTensorOnWindow X P Ω w
        (cutColumn η (dG k) - chartError V η (cut (s.first k))) p (letterFluxCost D (B 1) b) := by
  intro V X K U cx cut G P A lift b p Ω lower
  let chart := F.varyingDomain (W.radius.trans_le la) hD
  have ha := W.radius.trans_le la
  refine (physicalMaskGate Q).elim fun J cmp => ?_
  refine Exists.elim (physicalRootTensorWith W F la hD ext
    Rₓ radial J cmp α β ξ hx hy sx mf fine s) fun dG root => ?_
  have weak := root.1
  have base := root.2
  have sym := physicalMask_symmetric E c R δ
  have loc := physicalMaskLocal F ha δ J cmp
  have dp := zero_lt_one.trans_le hD
  have norm : ‖(energyTransverse I₀).comp chart.toGraph.toContinuousLinearMap‖ ≤ Real.sqrt D := by
    exact (varying_transverse_norm (m := 3) I₀ (F.lp 0 Fin.elim0) chart
      (a := 1/D) (b := D) (one_div_pos.mpr dp) ((div_le_one dp).mpr hD) hD
      (F.lp_comparison ha)).trans_eq (by rw [one_div, inv_inv])
  refine ⟨dG, weak, ?_⟩
  intro k w hit
  have first := physicalFirstOfRoot F ha δ (Ω := ball 0 L) (ball_subset_ball la) ξ J cmp s G dG weak base k
  let dir : Fin 1 → Phys := Fin.cons (yAxis k) Fin.elim0
  exact seedLetterTensor I₀ J₀ J (F.lp 0 Fin.elim0) chart (physicalEvaluation_injective Q)
    cmp sym loc P lift.fixed lift.action lift.commute (F.lp 1 dir)
    (lift.coeff 1 Nat.one_pos dir) norm hb (F.lp_axis_bound k)
    Ω (ball 0 L) isOpen_ball ξ η sy s k (dG k) w hit lower first

end ThermalCrystals.Ground.ColdGain
