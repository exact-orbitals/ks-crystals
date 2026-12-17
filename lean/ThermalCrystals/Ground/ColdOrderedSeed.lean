import ThermalCrystals.Ground.ColdRootForm
import ThermalCrystals.Ground.ColdOrderedLetters
import ThermalCrystals.Ground.ColdOrderedSourceBounds
import ThermalCrystals.Ground.ColdOrderedPair
import ThermalCrystals.Ground.ColdPairPhysical
import ThermalCrystals.Ground.ColdPhysicalState
import ThermalCrystals.Ground.ColdLowerSeed
import ThermalCrystals.Ground.ColdCountSource
import ThermalCrystals.Ground.PhysicalSecondTagValue
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! # Two successive X gains on a common observation window

The root equation runs at ω, the letters at θ and the ordered pairs at ξ.
Each gives a form column and a measured jet on the next smaller window.
Only scalar cutoffs remain to bring the earlier estimates to the last
window χ. All four windows use the same Y cutoff.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set
namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic AxisBootstrap LiftRegularity GroundCell

local notation "Word" => List (Fin 3)

private theorem narrowRows {n q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (χ ξ : Cutoff n) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    {η : Cutoff 3} {u : Space n × Phys → H} {b : List (Fin n) → ℝ}
    (rows : TopZeroHasRows q (m1_box ξ η u) b) :
    TopZeroHasRows q (m1_box χ η u) (orderedCutCost q χ b) := by
  have cut := orderedCutRows χ rows
  rw [m1_box, cutColumn_plateau χ ξ flat] at cut
  exact cut

/-- The window, form comparison and cutoffs are fixed before the smear.
The X order can vary while the final radius stays fixed. -/
structure OrderedSeedWindow (d : ℕ) where
  radius : ℝ
  b : ℝ
  L : ℝ
  a : ℝ
  C₀ : ℝ
  D₀ : ℝ
  K : ℕ → ℝ
  win : CountWindows radius (2*d+3)
  α : Cutoff (2*d+3)
  β : Cutoff 3
  L_pos : 0 < L
  L_le_b : L ≤ b
  L_le_a : L ≤ a
  one_le_D₀ : 1 ≤ D₀
  K_nonneg : ∀ j, 0 ≤ K j
  flat : ∀ x ∈ win.domain, win.ξ x = 1
  support_ξ : tsupport (⇑win.ξ) ⊆ ball 0 L
  support_η : tsupport (⇑win.η) ⊆ ball 0 L
  α_one : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1
  β_one : ∀ y ∈ ball (0 : Phys) L, β y = 1

section
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner

-- No proof here compares two cells. Generating constructor injectivity
-- would compare the dependent form and seed fields during elaboration.
set_option genInjectivity false in
/-- The physical data fixed before selecting a measured source or an incoming
jet. Each gain uses a single raw source, fine mode and matching seed. -/
structure OrderedSeedCell {d : ℕ} {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (cfg : OrderedSeedWindow d) (c R : Phys) (δ D : ℝ)
    (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (i : Fin (2*d+1)) where
  g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green
  Q : RootExteriorForm E hn g c R δ cfg.C₀
  geom : RootWindow E hn g c R δ cfg.L
  F : PhysicalSecondTagFields Q cfg.a cfg.D₀ cfg.K
  Y : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys →
    ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
  U : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys →
    ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
  ext : DegreeExternal E hn g c R δ cfg.L d i Y
  fine : G1RetainedModeJet (d := d) cfg.b D (fun z =>
    E.twoHolePhysicalSmoothMask c R (δ/2)
      (E.twoHoleLiftedMode hn c R (centreCharge M c) (centreCharge M R) d i z)) U
  seed : YSeed (Q.evaluation.restrictScalars ℝ) (topZeroBox cfg.α cfg.β (U [] []))

variable {d : ℕ}
local notation "Nₓ" => (2*d+3)
local notation "XWord" => List (Fin Nₓ)

set_option maxHeartbeats 400000 in
/-- Fix one budget before choosing the weight and cell. The observation
reads the selected weight, while the loss may use a second reading.
At p = d the retained mode supplies the incoming jet. At p = d+1
the same estimate on the wider window supplies it. -/
theorem physicalWeightOrderedSeed {Λ : Lattice} {p : ℕ} (short : 2*p < 2*d+3)
    (M : NeutralMotif Λ) (c R : Phys)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (o G D D' : ℝ)
    (loss : Cutoff Nₓ → XWord → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (cfg : OrderedSeedWindow d) :
    let win := cfg.win
    let Z := centreCharge M c
    let ζ := centreCharge M R
    ∃ price : Word → XWord → ℝ, ∀ (wt : TwoHoleWeightW1) {l : ℕ} {hl : 1 ≤ l}
      {E : GroundCell M l hl} {hn : 2 ≤ M.q*l^3} {i : Fin (2*d+1)}
      (cell : OrderedSeedCell cfg c R δ D E hn i),
      let S := Λ.supercell l hl
      ∀ Y₁ : XWord → Word → PartialWaveSpace d × Phys → ColumnSpace' S (M.q*l^3-2),
      let B := E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) wt
      let J := E.twoHolePhysicalSmoothMask c R δ
      let A := (J.comp B).restrictScalars ℝ
      let T := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
      let I := cell.Q.evaluation.restrictScalars ℝ
      let X := cell.F.varyingValue (cell.geom.radius.trans_le cfg.L_le_a) cfg.one_le_D₀
      IsMixedSobolevJet p 2 Y₁ → mixedJetNormSq Y₁ p 2 ≤ G^2 →
      (fun z => T (A (cell.Y [] [] z))) =ᵐ[volume.restrict
        (ball (0 : PartialWaveSpace d × Phys) cfg.L)] Y₁ [] [] →
      ∀ W : XWord → Word → PartialWaveSpace d × Phys → ColumnSpace' S (M.q*l^3-2),
        IsMixedSobolevJet (p+1) 2 W → mixedJetNormSq W (p+1) 2 ≤ D'^2 →
        ∀ P : Gate X,
          Function.Injective X →
          (∀ z, P.observe z = T.compLpL 2 volume (A.compLpL 2 volume z)) →
          SeedReads I A (J.restrictScalars ℝ) cfg.α cfg.β (f := cell.U [] []) cell.seed (W []) →
          (∀ χ ξ : Cutoff Nₓ, (∀ x ∈ tsupport (⇑χ), ξ x = 1) →
            (∀ x ∈ tsupport (⇑ξ), cfg.α x = 1) →
            ∀ {v : Word}, v.length ≤ 2 → ∀ {w : energyGraph Nₓ X},
              energyValue X w = seedColumn I (J.restrictScalars ℝ) ξ win.η cell.seed v →
              P.CutRows (p+1) χ w (m1_box χ win.η (fun t => T (W [] v t)))
                (topZeroBoxCost ξ win.η |D'|) (topZeroBoxCost χ win.η |D'|) (loss χ)) →
          ∀ v : Word, v.length ≤ 2 →
            TopZeroHasRows (p+2) (m1_box win.χ win.η (fun z => T (W [] v z))) (price v) := by
  intro win Z ζ
  refine Exists.elim (padInside cfg.L_pos win.ξ cfg.support_ξ) fun θ pad₁ => ?_
  refine Exists.elim pad₁ fun r₁ in₁ => ?_
  have st := in₁.1
  have sub₁ := in₁.2.1
  have flat₁ := in₁.2.2
  refine Exists.elim (padInside cfg.L_pos θ st) fun ω pad₀ => ?_
  refine Exists.elim pad₀ fun r₀ in₀ => ?_
  have so := in₀.1
  have sub₀ := in₀.2.1
  have flat₀ := in₀.2.2
  let mid := win.padX θ r₁ sub₁ flat₁
  let out := mid.padX ω r₀ sub₀ flat₀
  let κ := twoHoleKappa Z d
  let box := fun ξ : Cutoff Nₓ => topZeroBoxCost ξ win.η |D'|
  let rootSourceCost := orderedRootSourceCost p θ ω win.η κ ζ cfg.C₀ D' G
  let letterSourceCost := orderedLetterSourceCost p win.ξ θ win.η κ ζ cfg.C₀ D' G
  let root := orderedGateCost p θ (box ω) (box θ) (loss θ) rootSourceCost (fun _ => 0)
  let b₀ := fun a => Real.sqrt cfg.D₀ * root a
  let letter := orderedGateCost p win.ξ (box θ) (box win.ξ) (loss win.ξ) letterSourceCost
    (orderedCutCost (p+1) win.ξ (letterFluxCost cfg.D₀ (cfg.K 1) b₀))
  let f₀ := orderedCutCost (p+1) win.ξ b₀
  let f₁ := fun a => Real.sqrt cfg.D₀ * letter a
  let price : Word → XWord → ℝ
    | [] => orderedCutCost (p+2) win.χ (nextCost (p+1) (box θ) root)
    | [_] => orderedCutCost (p+2) win.χ (nextCost (p+1) (box win.ξ) letter)
    | j :: k :: _ => orderedPairCost p win.χ win.ξ win.η κ ζ cfg.C₀ D' G cfg.D₀
        (cfg.K 1) (cfg.K 2) f₀ f₁ (box win.ξ) (box win.χ) (loss win.χ) j k
  refine ⟨price, ?_⟩
  intro wt l hl E hn i cell S Y₁ B J A T I X
  intro jet cap₁ eq W kin cap P inj factor read measured
  let chart := cell.F.varyingDomain (cell.geom.radius.trans_le cfg.L_le_a) cfg.one_le_D₀
  have dim : 2 < Nₓ := by omega
  let Rₓ := m1XForce I dim κ
  have radial := xForce_read I dim κ
  let Jr := physicalMask E c R δ
  refine (physicalWeightLiftRep cell.F (cell.geom.radius.trans_le cfg.L_le_a)
    μ hμ c R Z ζ (o+ρ) hδ wt P.observe factor).elim fun lift => ?_
  have mf := cell.fine.1.memLp [] [] (by simp) (by simp)
  have fineEq := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball cfg.L_le_b) cell.fine.2.2
  have hT := physicalMask_norm_le E c R (2*δ)
  have absorb := physicalWeightAbsorb E μ hμ c R Z ζ (o+ρ) hδ wt
  let rows := fun (w : CountWindows cfg.radius Nₓ) (sub : tsupport (⇑w.ξ) ⊆ ball 0 cfg.L)
      (inside : tsupport (⇑w.η) ⊆ ball 0 cfg.L) =>
    physicalModeYRows cell.geom cell.F cfg.L_le_a cfg.one_le_D₀ cfg.K_nonneg cell.ext cfg.α cfg.β
      w.ξ w.η cfg.α_one cfg.β_one sub inside mf fineEq cell.seed
  let source := fun (χ ξ : Cutoff Nₓ) (small : tsupport (⇑χ) ⊆ ball 0 cfg.L)
      (big : tsupport (⇑ξ) ⊆ ball 0 cfg.L) (r : ℝ) (sub : tsupport (⇑χ) ⊆ ball 0 r)
      (one : ∀ x ∈ ball (0 : PartialWaveSpace d) r, ξ x = 1) =>
    orderedObservedSourceBounds (p := p) dim short X A T P.observe factor hT
      I (physicalEvaluation_injective cell.Q) Jr absorb χ ξ win.η κ ζ cfg.C₀ Rₓ radial
      (Ω := ball 0 r) isOpen_ball sub one cell.seed kin cap read (fun x h => cfg.α_one x (big h))
      (O := ball 0 cfg.L) isOpen_ball cfg.β_one cfg.support_η cell.ext.jetFull jet cap₁
      (U := ball (0 : PartialWaveSpace d × Phys) cfg.L) measurableSet_ball
      ((Set.prod_mono small cfg.support_η).trans (ball_prod_same _ _ _).subset) eq
  -- Read the root on θ, where it enters the first-letter flux.
  have rootRows := physicalOrderedRoot (p := p) cell.geom cell.F cfg.L_le_a cfg.one_le_D₀
    cell.ext Rₓ radial out so cfg.support_η cfg.α cfg.β cfg.α_one cfg.β_one
    mf fineEq cell.seed P inj lift.fixed (rows out so cfg.support_η) θ sub₀
    (W := W) (measured θ ω (fun x h => flat₀ x (sub₀ h)) (fun x h => cfg.α_one x (so h)))
    (g₀ := rootSourceCost) (And.left (source θ ω st so r₀ sub₀ flat₀))
  have base := rootRows.1
  have empty := rootRows.2
  have rootValue := read.paddedBox T P.observe factor θ win.η (ball 0 cfg.L) isOpen_ball
    (fun x h => cfg.α_one x (st h)) cfg.β_one cfg.support_η
    (v := []) (by simp) (kin.memLp [] [] (by simp) (by simp))
  -- Transport along the read identity as a term. A rewrite searches the goal
  -- across two instance paths and does not find the left side.
  have rootForm : LowerColumn I
      (P.observe.compLpL 2 volume (seedColumn I Jr θ win.η cell.seed [])) b₀ (p+1) :=
    (congrArg (fun u => LowerColumn I u b₀ (p+1)) rootValue).mpr base
  have plateau : ∀ x ∈ tsupport (⇑win.ξ), θ x = 1 := fun x h => flat₁ x (sub₁ h)
  have letters := physicalOrderedLetters (p := p) cell.geom cell.F cfg.L_le_a cfg.one_le_D₀
    cell.ext Rₓ radial mid st cfg.support_η cfg.α cfg.β cfg.α_one cfg.β_one
    mf fineEq cell.seed P inj lift (rows mid st cfg.support_η) win.ξ sub₁
    (W := W) (measured win.ξ θ plateau (fun x h => cfg.α_one x (st h)))
    (cfg.K_nonneg 1) (g₁ := letterSourceCost) rootForm
    (And.right (source win.ξ θ cfg.support_ξ st r₁ sub₁ flat₁))
  intro v hv
  match v with
  | [] => exact narrowRows win.χ θ mid.flat empty
  | [j] => exact narrowRows win.χ win.ξ win.flat (letters j).2
  | [j,k] =>
    have pairRows := physicalPairRows (d := d) (q := p+1)
      cell.geom cell.F cfg.L_le_a cfg.one_le_D₀ cfg.K_nonneg cell.ext
      win cfg.support_ξ cfg.support_η cfg.flat cfg.α cfg.β cfg.α_one cfg.β_one
      cfg.L_le_b cell.fine cell.seed (A := A) P lift hT kin cap read jet eq
      (f₀ := f₀) (f₁ := f₁) (base.narrow win.ξ plateau) (fun t => (letters t).1)
    have tight := pairRows.1
    have cost := pairRows.2.1
    have pairs := pairRows.2.2
    refine Exists.elim (physicalMeasuredWords cell.F (cell.geom.radius.trans_le cfg.L_le_a)
      cfg.one_le_D₀ Jr win.ξ win.η cell.seed (rows win cfg.support_ξ cfg.support_η) _
      (measured win.χ win.ξ win.flat (fun x h => cfg.α_one x (cfg.support_ξ h))) [j,k] hv) fun w word => ?_
    have hit := word.1
    have cut := word.2
    exact orderedPairRows (p := p) I (cell.F.lp 0 Fin.elim0) chart cfg.one_le_D₀
      (cell.F.lp_comparison (cell.geom.radius.trans_le cfg.L_le_a)) dim short win κ ζ cfg.C₀
      (cfg.K 1) (cfg.K 2) f₀ f₁ j k
      P inj tight cost jet cap₁ (w := w) cut (pairs j k w hit)
  | _ :: _ :: _ :: _ => simp at hv

end

end ThermalCrystals.Ground.ColdGain
