import ThermalCrystals.Ground.ColdOrderedCount
import ThermalCrystals.Ground.ColdOrderedSourceEstimate
import ThermalCrystals.Ground.ColdLetterPhysical
import ThermalCrystals.Ground.ColdRootForm
import ThermalCrystals.Ground.ColdRootXTensor
import ThermalCrystals.Ground.ColdPhysicalState
import ThermalCrystals.Ground.PhysicalSecondTagValue
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! # The root and the three letters on one observation window

The observations at ξ and χ use the same state as the equation.
The graph gives the form column for the next equation and the measured
derivatives through order p+2 at χ. Only the loss can use a second weight.
-/

noncomputable section
set_option autoImplicit false
-- The unused-variable check walks each finished proof term without sharing
-- and does not return on these terms. It consumes no heartbeats.
set_option linter.unusedSectionVars false
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner

/-- The zero flux has zero rows at every X order, on any fibre. -/
private theorem zeroFluxRows {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (p : ℕ) (χ : Cutoff n) :
    TopZeroHasRows p (cutColumn χ (0 : Column n E)) (fun _ => 0) := by
  rw [← tagCutMap_apply, map_zero]
  refine ⟨fun _ => 0, rfl, fun _ _ => ?_, fun _ _ => by simp⟩
  exact (weakGradient_iff_tests (0 : Column n E) (fun _ => 0)).mpr (by intros; simp)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q*l^3} {c R : Phys} {δ L C a D : ℝ} {B : ℕ → ℝ}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {Q : RootExteriorForm E hN g c R δ C}

-- Every numeral in a type index carries its type. An untyped numeral leaves
-- instance metavariables pending in each type that mentions the index, and
-- instance search on those types then runs without its cache.
variable {d p : ℕ} (geom : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)
    {i : Fin (2*d+1)}
    {Y : List (Fin ((2:ℕ)*d+(3:ℕ))) → List (Fin 3) → PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q*l^(3:ℕ)-(2:ℕ))}
    (ext : DegreeExternal E hN g c R δ L d i Y)
    (Rₓ : energyGraph ((2:ℕ)*d+(3:ℕ)) (Q.evaluation.restrictScalars ℝ) →L[ℝ]
      Column ((2:ℕ)*d+(3:ℕ)) (ColumnSpace' (Λ.supercell l hl) (M.q*l^(3:ℕ)-(2:ℕ))))
    (radial : ∀ v, ⇑(Rₓ v) =ᵐ[volume] fun x => axisPoint (twoHoleKappa (centreCharge M c) d) 0 x
      (energyValue (Q.evaluation.restrictScalars ℝ) v x)
      (fun j => energyGradient (Q.evaluation.restrictScalars ℝ) j v x))
    {r : ℝ} (win : CountWindows r ((2:ℕ)*d+(3:ℕ))) (sx : tsupport (⇑win.ξ) ⊆ ball 0 L)
    (sy : tsupport (⇑win.η) ⊆ ball 0 L) (α : Cutoff ((2:ℕ)*d+(3:ℕ))) (β : Cutoff 3)
    (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1) (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {f : PartialWaveSpace d × Phys → ColumnSpace' (Λ.supercell l hl) (M.q*l^(3:ℕ)-(2:ℕ))}
    (mf : MemLp f 2 volume)
    (fine : f =ᵐ[volume.restrict (ball 0 L)] fun z => E.twoHolePhysicalSmoothMask c R (δ/2)
      (E.twoHoleLiftedMode hN c R (centreCharge M c) (centreCharge M R) d i z))
    (seed : YSeed (Q.evaluation.restrictScalars ℝ) (topZeroBox α β f))

variable (P : Gate (F.varyingValue (geom.radius.trans_le la) hD))
    (inj : Function.Injective (F.varyingValue (geom.radius.trans_le la) hD))
    (fixed : ((physicalMask E c R δ).compLpL 2
      (volume : Measure Phys)).comp P.observe = P.observe)
    {A : ColumnSpace' (Λ.supercell l hl) (M.q*l^(3:ℕ)-(2:ℕ)) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q*l^(3:ℕ)-(2:ℕ))}
    (lift : PhysicalLift F (physicalMask E c R δ)
      (physicalMask E c R (2*δ)) A P.observe)
    (rows : YEnergyRows (Q.evaluation.restrictScalars ℝ)
      (physicalMask E c R δ) win.ξ win.η seed)
    (χ : Cutoff ((2:ℕ)*d+(3:ℕ))) (sub : tsupport (⇑χ) ⊆ win.domain)
    {W : List (Fin ((2:ℕ)*d+(3:ℕ))) → List (Fin 3) → PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q*l^(3:ℕ)-(2:ℕ))}
    {outerBudget innerBudget lossBudget : List (Fin ((2:ℕ)*d+(3:ℕ))) → ℝ}
    (measured : ∀ {v : List (Fin 3)}, v.length ≤ 2 →
      ∀ {w : energyGraph ((2:ℕ)*d+(3:ℕ)) (F.varyingValue (geom.radius.trans_le la) hD)},
      energyValue (F.varyingValue (geom.radius.trans_le la) hD) w =
        seedColumn (Q.evaluation.restrictScalars ℝ)
          (physicalMask E c R δ) win.ξ win.η seed v →
      P.CutRows (p+1) χ w (m1_box χ win.η (fun t =>
        physicalMask E c R (2*δ) (W [] v t)))
        outerBudget innerBudget lossBudget)

-- Keep notation that uses section variables after the shared binders.
local notation "H₀" => ColumnSpace' (Λ.supercell l hl) (M.q*l^(3:ℕ)-(2:ℕ))
local notation "ζ₀" => centreCharge M R
local notation "Nₓ" => ((2:ℕ)*d+(3:ℕ))
local notation "XWord" => List (Fin Nₓ)
local notation "I₀" => Q.evaluation.restrictScalars ℝ
local notation "J₀" => physicalMask E c R δ
local notation "T₀" => physicalMask E c R (2*δ)
local notation "chart₀" => F.varyingDomain (geom.radius.trans_le la) hD
local notation "X₀" => F.varyingValue (geom.radius.trans_le la) hD

include ext radial sx sy hx hy mf fine inj rows sub measured

set_option maxHeartbeats 400000 in
include fixed in
/-- The root equation has zero flux at every X order. -/
theorem physicalOrderedRoot {g₀ : XWord → ℝ}
    (source :
      let G := chartSourceWith I₀ J₀ Rₓ ζ₀ C win.ξ seed.root (Y [] [])
      ∀ w : energyGraph Nₓ X₀, energyValue X₀ w = seedColumn I₀ J₀ win.ξ win.η seed [] →
        CorrectedSourceRows I₀ (physicalEvaluation_injective Q) χ win.ξ win.η P.observe p
          seed.root G g₀) :
    let u := m1_box χ win.η (fun t => T₀ (W [] [] t))
    let cost := orderedGateCost p χ outerBudget innerBudget lossBudget g₀ (fun _ => 0)
    LowerColumn I₀ u (fun a => Real.sqrt D * cost a) (p+1) ∧
      TopZeroHasRows (p+2) u (nextCost (p+1) innerBudget cost) := by
  refine Exists.elim (physicalMeasuredWords F (geom.radius.trans_le la) hD
    J₀ win.ξ win.η seed rows _ measured [] (by simp)) fun w word => ?_
  have hit := word.1
  have obsRows := word.2
  have off := physicalRootXTensorOfFixed geom F la hD ext Rₓ radial
    win sx sy α β hx hy mf fine seed
    P fixed w hit
  exact orderedGateRows (p := p) I₀ (F.lp 0 Fin.elim0) chart₀ hD
    (F.lp_comparison (geom.radius.trans_le la)) (by omega : 2 < Nₓ) P inj win.isOpen χ sub
    (w := w) obsRows off (source w hit) (zeroFluxRows (p+1) χ)

set_option maxHeartbeats 400000 in
include lift in
/-- All letters use one derivative family of the physical source. The
last X cutoff acts on the very flux selected by the tensor equation. -/
theorem physicalOrderedLetters (hb : 0 ≤ B 1) {b g₁ : XWord → ℝ}
    (lower : LowerColumn I₀
      (P.observe.compLpL 2 volume (seedColumn I₀ J₀ win.ξ win.η seed [])) b (p+1))
    (source :
      let G := chartSourceWith I₀ J₀ Rₓ ζ₀ C win.ξ seed.root (Y [] [])
      ∀ dG : Fin 3 → Column 3 (Column Nₓ H₀), HasHilbertWeakGradientN G (fun j => dG j) →
      ∀ (k : Fin 3) (w : energyGraph Nₓ X₀), energyValue X₀ w = seedColumn I₀ J₀ win.ξ win.η seed [k] →
        CorrectedSourceRows I₀ (physicalEvaluation_injective Q) χ win.ξ win.η P.observe p
          (seed.first k) (dG k) g₁) :
    let flux := orderedCutCost (p+1) χ (letterFluxCost D (B 1) b)
    let cost := orderedGateCost p χ outerBudget innerBudget lossBudget g₁ flux
    ∀ k : Fin 3,
      let u := m1_box χ win.η (fun t => T₀ (W [] [k] t))
      LowerColumn I₀ u (fun a => Real.sqrt D * cost a) (p+1) ∧
        TopZeroHasRows (p+2) u (nextCost (p+1) innerBudget cost) := by
  intro flux cost
  refine Exists.elim (physicalWeightLetterTensor geom F la hD hb ext
    Rₓ radial win.ξ win.η sx sy α β hx hy mf fine seed P lift win.domain lower) fun dG tensor => ?_
  have weak := tensor.1
  have letters := tensor.2
  intro k
  refine Exists.elim (physicalMeasuredWords F (geom.radius.trans_le la) hD
    J₀ win.ξ win.η seed rows _ measured [k] (by simp)) fun w word => ?_
  have hit := word.1
  have obsRows := word.2
  refine Exists.elim (letters k w hit) fun S flux => ?_
  have off := flux.1
  have paid := flux.2
  exact orderedGateRows (p := p) I₀ (F.lp 0 Fin.elim0) chart₀ hD
    (F.lp_comparison (geom.radius.trans_le la)) (by omega : 2 < Nₓ) P inj win.isOpen χ sub
    (w := w) obsRows off
    (source dG weak k w hit) (orderedCutRows χ paid)

end ThermalCrystals.Ground.ColdGain
