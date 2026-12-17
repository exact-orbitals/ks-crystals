import ThermalCrystals.Ground.ColdRootForm
import ThermalCrystals.Ground.ColdPairProduct
import ThermalCrystals.Ground.ColdPairRead
import ThermalCrystals.Ground.ColdPairRows
import ThermalCrystals.Ground.ColdLowerExternal
import ThermalCrystals.Ground.ColdLowerForm
import ThermalCrystals.Ground.ColdLetterLift
import ThermalCrystals.Ground.ColdRootRows
import ThermalCrystals.Ground.ColdRootXTensor
import ThermalCrystals.Ground.PhysicalSecondTagAxis
import ThermalCrystals.Ground.PhysicalSecondTagValue
import ThermalCrystals.Ground.ColdJetContraction
import ThermalCrystals.Ground.ColdOrderedPair
import ThermalCrystals.Ground.ColdSeedState
import ThermalCrystals.Ground.MixedRetainedMode

/-! # The ordered pair for a factored physical observation

The padded root supplies the equation. The kinetic jet and the three lower
form columns pay for it on the original window. Only the chosen lower
witnesses occur in the flux, even when the letters coincide.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic AxisBootstrap LiftRegularity GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner
attribute [local instance] normPhysicalGraph

local notation "Word" => List (Fin 3)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q*l^3} {c R : Phys} {δ L C₀ a D : ℝ} {K : ℕ → ℝ}
local notation "S₀" => Λ.supercell l hl
-- Every numeral in an index notation carries its type. An untyped numeral leaves
-- instance metavariables pending in each type that mentions the index.
local notation "N₀" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "H₀" => ColumnSpace' S₀ N₀
local notation "Z₀" => centreCharge M c
local notation "ζ₀" => centreCharge M R
variable {d : ℕ}
local notation "Nₓ" => ((2:ℕ)*d+(3:ℕ))
local notation "Sheet₀" => List (Fin Nₓ) → Word → PartialWaveSpace d × Phys → H₀
variable {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {Q : RootExteriorForm E hN g c R δ C₀}
local notation "I₀" => Q.evaluation.restrictScalars ℝ
local notation "J₀" => physicalMask E c R δ

set_option maxHeartbeats 400000 in
/-- Test the physical pair at degree d and any X order q.
Use the lifted X force for the padded equation and for the ordered test.
The caller estimates the ordinary source. -/
theorem physicalPairRows {q : ℕ} (geom : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D K) (la : L ≤ a) (hD : 1 ≤ D) (hK : ∀ t, 0 ≤ K t)
    {i : Fin (2*d+1)} {Y : Sheet₀} (ext : DegreeExternal E hN g c R δ L d i Y)
    {p : ℝ} (win : CountWindows p Nₓ) (sx : tsupport (⇑win.ξ) ⊆ ball 0 L)
    (sy : tsupport (⇑win.η) ⊆ ball 0 L) (flat : ∀ x ∈ win.domain, win.ξ x = 1)
    (α : Cutoff Nₓ) (β : Cutoff 3) (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1)
    (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {b D' : ℝ} (lb : L ≤ b) {U : Sheet₀}
    (fine : G1RetainedModeJet (d := d) b D' (fun z => E.twoHolePhysicalSmoothMask c R (δ/2)
      (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z)) U)
    (s : YSeed I₀ (topZeroBox α β (U [] [])))
    {A : H₀ →L[ℝ] H₀} :
    let X := F.varyingValue (geom.radius.trans_le la) hD
    let T := physicalMask E c R (2*δ)
    ∀ (P : Gate X) (data : PhysicalLift F J₀ T A P.observe),
      ‖T‖ ≤ 1 → ∀ {W Y₁ : Sheet₀} {C : ℝ}, IsMixedSobolevJet q 2 W → mixedJetNormSq W q 2 ≤ C^2 →
      SeedReads I₀ A J₀ α β (f := U [] []) s (W []) →
      ∀ {r : ℕ}, IsMixedSobolevJet r 2 Y₁ →
      (fun z => T (A (Y [] [] z))) =ᵐ[volume.restrict
        (ball (0 : PartialWaveSpace d × Phys) L)] Y₁ [] [] →
      let box := fun v => m1_box win.ξ win.η (fun t => T (W [] v t))
      ∀ {f₀ f₁ : List (Fin Nₓ) → ℝ}, LowerColumn I₀ (box []) f₀ q →
      (∀ t, LowerColumn I₀ (box [t]) f₁ q) →
      let U₁ := fun w v z => T (W w v z)
      let κ := twoHoleKappa Z₀ d
      IsMixedSobolevJet q 2 U₁ ∧ mixedJetNormSq U₁ q 2 ≤ C^2 ∧
      ∀ (j k : Fin 3) (w : energyGraph Nₓ X),
      energyValue X w = seedColumn I₀ J₀ win.ξ win.η s [j,k] →
      Nonempty (PairTensorOnWindow P win w κ ζ₀ C₀ j k U₁ Y₁ q C D (K 1) (K 2) f₀ f₁) := by
  rintro X T ⟨form, O, loss, xcomm, symm, loc⟩
    ⟨b₀, lift, fibre, observe, act, commute, fixed, factor, -⟩
  have ha := geom.radius.trans_le la
  let chart := F.varyingDomain ha hD
  -- Fix the multiplier before choosing the padded states and reading either window.
  change O = _ at observe
  subst O
  let observed := ((twoHoleColumnMult S₀ b₀).restrictScalars ℝ).compLpL 2 (volume : Measure Phys)
  intro hT W Y₁ C wide cap read r₁ source eq
  intro box f₀ f₁ base letters U₁ κ
  -- The root law uses []. The product also tests the padded [j,k] state.
  refine Exists.elim (padInside geom.radius win.η sy) fun padY inside => ?_
  refine Exists.elim inside fun t inner => ?_
  have sp := inner.1
  have sub := inner.2.1
  have plateau := inner.2.2
  let pad : CountWindows p Nₓ := { win with
    η := padY
    y_one := fun y h => plateau y (sub (subset_tsupport _ (by
      rw [Function.mem_support, win.y_one y h]
      exact one_ne_zero))) }
  have hm : 2 < 2*d+3 := by omega
  let Rₓ := m1XForce I₀ hm κ
  have radialX := xForce_read I₀ hm κ
  have mf := fine.1.memLp [] [] (by simp) (by simp)
  have same := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball lb) fine.2.2
  have rows := physicalModeYRows (d := d) geom F la hD hK ext α β win.ξ padY
    hx hy sx sp mf same s
  choose! r states using rows.states chart
  have root := physicalRootXTensorOfFixed (d := d) geom F la hD ext Rₓ radialX
    pad sx sp α β hx hy mf same s ⟨form, observed, loss, xcomm, symm, loc⟩
    fixed (r []) (states [] (by simp))
  refine (physicalMaskGate Q).elim fun J smooth => ?_
  -- State the agreement for the multiplier itself. Rewriting the product law's
  -- goal with `fibre` searches every subterm across two instance paths.
  have eqMult : (fun z => ((twoHoleColumnMult S₀ b₀).restrictScalars ℝ) (Y [] [] z))
      =ᵐ[volume.restrict (ball (0 : PartialWaveSpace d × Phys) L)] Y₁ [] [] :=
    Filter.EventuallyEq.trans
      (Filter.Eventually.of_forall fun z => DFunLike.congr_fun fibre (Y [] [] z)) eq
  have external := externalBoxAgreement ((twoHoleColumnMult S₀ b₀).restrictScalars ℝ)
    win.ξ padY ext.jetFull source
    (O := ball (0 : PartialWaveSpace d × Phys) L) measurableSet_ball
    ((Set.prod_mono sx sp).trans (ball_prod_same _ _ _).subset) eqMult [] (by simp)
  have measured (η : Cutoff 3) (hη : tsupport (⇑η) ⊆ ball 0 L) (m : Word) (hm : m.length ≤ 2) :=
    read.paddedBox T observed factor win.ξ η (ball 0 L) isOpen_ball
      (fun x h => hx x (sx h)) hy hη (v := m) hm (wide.memLp [] m (by simp) hm)
  have tight : IsMixedSobolevJet q 2 U₁ := wide.map_clm T
  have cost : mixedJetNormSq U₁ q 2 ≤ C^2 := (wide.normSq_map_le T hT).trans cap
  have hr := (F.graph_norms ha hD).1
  have hi : ‖I₀‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    exact (Q.evaluation.le_opNorm z).trans (mul_le_mul_of_nonneg_right Q.contractive (norm_nonneg _))
  let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
  refine Exists.elim base fun u root₀ => ?_
  have ueq := root₀.1
  have hu := root₀.2
  have h₀ := ueq.trans (measured win.η sy [] (by simp)).symm
  refine ⟨tight, cost, ?_⟩
  intro j k w hit
  refine Exists.elim (letters j) fun uj first => ?_
  have jeq := first.1
  have hj := first.2
  refine Exists.elim (letters k) fun uk second => ?_
  have keq := second.1
  have hk := second.2
  let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
  refine (pairDriftFluxRows (n := Nₓ) (q := q) I₀ hi chart.toGraph (D := D) hr
    win.ξ win.η ζ₀ j k (U := U₁) (C := C) tight cost B₂ B₁ (K := K) (hK 1) (hK 2)
    (F.lp_pair_axis_bound j k) (fun i => F.lp_axis_bound i)
    (u := u) (uj := uj) (uk := uk) (f₀ := f₀) (f₁ := f₁) hu hj hk).elim fun g₁ rows => ?_
  have radial := rows.1
  let Ω := win.domain \ {0}
  have ho : IsOpen Ω := win.isOpen.inter isClosed_singleton.isOpen_compl
  let driftCol := pairDriftColumn ζ₀ k g₁
  -- Use the same three form columns for the product test and the estimate.
  have hⱼ := jeq.trans (measured win.η sy [j] (by simp)).symm
  have hₖ := keq.trans (measured win.η sy [k] (by simp)).symm
  have law := pairProduct F ha chart J₀ J smooth form (b := b₀) lift act
    win.ξ padY win.η κ ζ₀ C₀ hm Rₓ radialX j k ho (fun x h => flat x h.1)
    (O := ball 0 t) isOpen_ball plateau sub (sy.trans (ball_subset_ball la)) s _
    (Y [] []) source (U₁ []) g₁ radial
    xcomm commute external (measured padY sp)
    r w states hit root u uj uk h₀ hⱼ hₖ
  refine ⟨⟨driftCol, _, law, ?_, rows.2.1, rows.2.2⟩⟩
  exact (congrArg _ hit).trans (measured win.η sy [j,k] (by simp))

end ThermalCrystals.Ground.ColdGain
