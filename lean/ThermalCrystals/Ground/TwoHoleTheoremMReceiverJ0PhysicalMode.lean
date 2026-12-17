import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0WindowCosts
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetterGraph
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPhysicalCuts
import ThermalCrystals.Ground.TwoHoleTheoremMFinalChart
import ThermalCrystals.Ground.MovingSmearFieldBasic
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Apply
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PhysicalLetter
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PhysicalPair
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PhysicalRoot

/-! # All three signed stages on the physical J₀ window -/

/-! # Restrict two test charts to one closed working ball -/

noncomputable section
open Set Metric
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))

/-- Use the sharp chart for geometry and increments. The finer chart
supplies just the second continuity statement. Neither auxiliary
exterior form enters the principal equation. -/
theorem TheoremMTestChart.m1_physical_chart {hn : 2 ≤ M.q*l^3} {hn' : M.q*l^3 = N₂+2}
    {g : GreenLocalRepresentative S E.cell.green} {c R : Phys} {δ r L : ℝ}
    (sharp : TheoremMTestChart E hn hn' g c R (δ/2) (2*r))
    (fine : TheoremMTestChart E hn hn' g c R ((δ/2)/2) (2*r))
    (hδ : 0 < δ) (hr : 0 < r) (pad : L ≤ r/8) :
    ‖toCoordCLM S‖ * r < 1/2 ∧
    (∀ x ∈ ball (0 : Phys) r, ‖greenProjection S x‖ ≤ ((δ/2)/2)/(l:ℝ)) ∧
    ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hn g c R (δ/2) z.1 z.2)
      (closedBall 0 r) ∧
    ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hn g c R ((δ/2)/2) z.1 z.2)
      (closedBall 0 r) ∧
    L ≤ greenInjectivityRadius S ∧ cellPoint S R - cellPoint S c ≠ 0 ∧
    (∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet N₂ (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
        |E.twoHolePotentialIncrement hn' g (cellPoint S c) (cellPoint S R) z q| ≤ sharp.Bd) ∧
    (∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 y| ≤ sharp.Bs) := by
  have gap : r < 2*r := by linarith
  have le : L ≤ 2*r := by linarith
  refine ⟨(mul_le_mul_of_nonneg_left gap.le (norm_nonneg _)).trans_lt sharp.fit, ?_,
    sharp.cont.mono (closedBall_subset_ball gap),fine.cont.mono (closedBall_subset_ball gap),
    le.trans sharp.inj,?_,fun z hz => sharp.inc z (closedBall_subset_closedBall le hz),
    fun y hy => sharp.selected y (closedBall_subset_closedBall le hy)⟩
  · intro x hx
    by_cases nz : x = 0
    · subst x
      have zero : greenProjection S 0 = 0 := by
        change cellPoint S 0 = 0
        simpa only [sub_self] using Transport.cellPoint_sub S (0 : Phys) 0
      rw [zero,norm_zero]
      positivity
    · exact (sharp.geo x 0 nz ((mem_ball_zero_iff.mp hx).trans gap)
        (by rw [norm_zero]; exact hr.trans gap)).2.2.1
  · rw [← Transport.cellPoint_sub]
    exact sharp.sep0

end ThermalCrystals.Ground
end

/-! # A common bound for the signed field rectangles -/

noncomputable section
namespace ThermalCrystals.Ground
open LiftRegularity M1Tight

/-- Increasing the cap keeps the chosen kinetic and form representatives. -/
theorem TheoremMRectangle.raise_cap {K Q : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup Q]
    [InnerProductSpace ℂ Q] [CompleteSpace Q] {d p : ℕ} {ev : Q →L[ℂ] K}
    {r s C cap : ℝ} {f : PartialWaveSpace d × Phys → K}
    (h : TheoremMRectangle d p ev r s C f) (pc : 0 ≤ C) (le : C ≤ cap) :
    TheoremMRectangle d p ev r s cap f := by
  obtain ⟨U,V,⟨ux,cx,rad,base⟩,uy,cy,hv,cv,hit⟩ := h
  have sq := pow_le_pow_left₀ pc le 2
  exact ⟨U,V,⟨ux,cx.trans sq,rad,base⟩,uy,cy.trans sq,hv,cv.trans sq,hit⟩

end ThermalCrystals.Ground
end

/-! # Three pre-cell budgets for the signed receiver entries -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open scoped BoundedContinuousFunction

/-- The open principal-chart plateaus contain both closed testing
balls. This permits the same physical cutoff data at every order. -/
theorem m1_window_cut_flat (f : Phys → ℝ) (c : Phys) {L b : ℝ} (gap : L < b)
    (plateau : ∀ x ∈ ball (0 : Phys) b, f (x+c) = 1) : EqOn f 1 (closedBall c L) := by
  intro z hz
  have left : z-c ∈ ball (0 : Phys) b := by
    rw [mem_ball_zero_iff,← dist_eq_norm_sub]
    exact (mem_closedBall.mp hz).trans_lt gap
  simpa only [sub_add_cancel,Pi.one_apply] using plateau (z-c) left

end ThermalCrystals.Ground.LiftRegularity
end

/-! # Lift the unit test gate without a second uniform IMS premise -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic LiftRegularity
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
attribute [local instance] GraphTransport.graphInner
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "H" => ColumnSpace' S N₂

open private m1_lift_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate

set_option maxHeartbeats 400000 in
/-- A bounded action in this one cell suffices for the initial signed
equations. The uniform IMS estimate is used after the J₀ retest. -/
theorem PhysicalSecondTagFields.m2_receiver_unit_gate
    {hn : M.q*l^3 = N₂+2} {green : GreenLocalRepresentative S E.cell.green}
    {c R : Phys} {δ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (Z ζ o : ℝ) :
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o 0 0 δ 2)).restrictScalars ℝ
    ∃ A : T.Carrier →L[ℝ] T.Carrier, J.comp A = (P.compLpL 2 volume).comp J := by
  intro I T J P
  refine (m1_lift_weight Q (E.twoHoleGateFirst μ hμ c R Z ζ o 0 0 δ 2)
    (E.twoHoleGateRep_perm μ hμ c R Z ζ o 0 0 δ 2)).elim fun L act => ?_
  let D₀ := energyMaskMap (m := 3) I (physicalEvaluation_injective Q) L P act
  let A := T.toGraph.symm.toContinuousLinearMap.comp (D₀.comp T.toGraph.toContinuousLinearMap)
  have read (z : T.Carrier) : T.toGraph (A z) = D₀ (T.toGraph z) := T.toGraph.apply_symm_apply _
  refine ⟨A,ContinuousLinearMap.ext (fun z => ?_)⟩
  change energyValue (n := 3) I (T.toGraph (A z)) =
    P.compLpL 2 volume (energyValue (n := 3) I (T.toGraph z))
  exact (congrArg (energyValue (n := 3) I) (read z)).trans (transverseMask_value I L P act _)

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GateKinetic ColumnEngine TransverseDomain
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
attribute [local instance] GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))

local notation "K" => ColumnSpace' S N₂

/-- Assemble the full unweighted receiver rectangle at a fixed
degree. The G₂ jet may have its own chart. Only its unweighted
source at depth zero is used, with the original green and δ/2. -/
theorem m2_receiver_physical_mode
    (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys) (Z ζ : ℝ)
    (eZ : twoHoleSiteCharge M l hl (cellPoint S c) = Z)
    (eζ : twoHoleSiteCharge M l hl (cellPoint S R) = ζ)
    {δ C r L rG sG M₁ : ℝ} (hδ : 0 < δ)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (o : ℝ)
    (sharp : TheoremMTestChart E hN hN' green c R (δ/2) (2*r))
    (fine : TheoremMTestChart E hN hN' green c R ((δ/2)/2) (2*r))
    (d : ℕ) (i : Fin (2*d+1)) (W : M1PhysicalCuts d r L)
    {a b D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B)
    (G : FullSpectatorFields Q b B) (ha : 0 < a) (hD : 1 ≤ D)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (cut : FieldTagCutoffs S) (U₀ : Lp Q.Carrier 2 (volume : Measure (Phys × Phys)))
    (rep : (fun z => Q.evaluation (U₀ z)) =ᵐ[volume] (E.physicalFrozenModeData hN F G cut U₀).value)
    (cx : ∀ x ∈ ball (0 : Phys) b, cut.χ (x+c) = 1)
    (cy : ∀ y ∈ ball (0 : Phys) b, cut.η (y+R) = 1)
    (modes : PrincipalGaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q)
      (F.lp 0 Fin.elim0) (F.varyingDomain ha hD) (measurableSet_ball (x := (0 : Phys)) (ε := b)) b C
      (twoHoleSiteCharge M l hl (cellPoint S c)) (twoHoleSiteCharge M l hl (cellPoint S R))
      (E.physicalFrozenModeData hN F G cut U₀))
    (hr : 0 < r) (rb : r ≤ b) (hL : 0 < L) (pad : L ≤ r/8)
    {rW A r' s' M₂ : ℝ} (lw : L ≤ rW) (lg : L ≤ rG) (ls : L ≤ sG)
    (lg' : L ≤ r') (ls' : L ≤ s')
    {ε r₂ s₂ oB Csh CB : ℝ} (hCB : 0 ≤ CB) (he : ε < 1/2) (rr : r ≤ r₂) (rs : r ≤ s₂)
    (tail : TwoHoleTailCell M c R Z ζ 0 1 1 ε δ r₂ s₂ oB μ ρ Csh CB l hl E hN)
    {U Y₂ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K}
    (unit : TopZeroChartJet (d := d) (d+3) A rW rW (fun z =>
      E.twoHolePhysicalSmoothMask c R δ (E.twoHoleLiftedMode hN c R Z ζ d i z)) U)
    (family : ∀ w : TwoHoleWeightW1, ∀ k ≤ 3,
      ∃ Y, TopZeroChartJet (d := d) (d+1) M₁ rG sG (fun z =>
        E.twoHoleDepthSmoothMask c R δ k (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) w
          (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z))) Y)
    (inner : TopZeroChartJet (d := d) (d+2) M₂ r' s' (fun z =>
      E.twoHoleDepthSmoothMask c R δ 0 (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z)) Y₂)
    {cap : ℝ} (price : m2ReceiverBudget Λ W δ Z ζ C D B A M₂ ≤ cap) :
    TheoremMRectangle d (d+3) Q.evaluation (L/8/2) (L/8/2) cap
      (fun z => E.twoHolePhysicalSmoothMask c R (8*δ) (E.twoHoleLiftedMode hN c R Z ζ d i z)) := by
  have chart := sharp.m1_physical_chart fine hδ hr pad
  have fit := chart.1
  have small := chart.2.1
  have cont := chart.2.2.1
  have fineCont := chart.2.2.2.1
  have inj := chart.2.2.2.2.1
  have sep := chart.2.2.2.2.2.1
  have inc := chart.2.2.2.2.2.2.1
  have sel := chart.2.2.2.2.2.2.2
  have pc : 0 ≤ m2ReceiverBudget Λ W δ Z ζ C D B A M₂ := Real.sqrt_nonneg _
  refine TheoremMRectangle.raise_cap ?_ pc price
  subst Z
  subst ζ
  let Z := twoHoleSiteCharge M l hl (cellPoint S c)
  let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
  have lr : L ≤ r := by linarith only [pad,hr]
  have gap : L < b := by linarith only [pad,hr,rb,hL]
  have hc := m1_window_cut_flat cut.χ c gap cx
  have hR := m1_window_cut_flat cut.η R gap cy
  have contL := cont.mono ((ball_subset_ball lr).trans ball_subset_closedBall)
  have la : L ≤ a := lr.trans (rb.trans ba)
  have sx := W.xs.trans (ball_subset_ball (half_le_self hL.le))
  have sy := W.sub.trans (ball_subset_ball (half_le_self hL.le))
  have supp : tsupport (⇑W.χ) ×ˢ tsupport (⇑W.ω) ⊆ ball (0 : Chart d) L := by
    intro z e
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp (sx e.1)) (mem_ball_zero_iff.mp (sy e.2))
  have py : ∀ y ∈ ball (0 : Phys) (L/8), W.ω y = 1 := fun y h =>
    W.ωflat y (subset_tsupport (⇑W.ν) (show W.ν y ≠ 0 by rw [W.νflat y h]; exact one_ne_zero))
  obtain ⟨U₁,one⟩ := family .one 3 (by decide)
  obtain ⟨Yf,jf⟩ := family .field 2 (by decide)
  obtain ⟨Y,two⟩ := family .one 2 (by decide)
  refine (E.m2_receiver_physical_root (M₁ := M₁) (A := A) (U := U)
    hN green c R hδ Q μ hμ o fit small cont lr lg ls d i Yf Y F G ha hD
    mat ba cut U₀ rep cx cy hr rb fineCont W.η (W.sy.trans (ball_subset_ball lr)) W.χ W.ω sx sy
    (fun y hy => W.flat y (W.sub hy)) lw modes jf two unit).elim fun w hw => ?_
  have read := hw.1
  have root := hw.2
  refine (F.m2_receiver_unit_gate ha hD μ hμ Z ζ (o+ρ)).elim fun gate cmp => ?_
  refine (PhysicalSecondTagFields.m2_receiver_apply
    (Q := Q) (X := U) (Y := Y) (Z₀ := Y₂) (A := A) (G₁ := M₁) (G₂ := M₂)
    hN green μ hμ c R Z ζ (o+ρ) hδ F ha hD d i W.χ W.ω
    lw lg ls lg' ls' supp W.ht (by linarith only [hL]) W.χflat py unit two inner gate cmp).elim
    fun N hA => ?_
  have cmpN := hA.1
  have finish := hA.2
  let I := Q.evaluation.restrictScalars ℝ
  let T := F.varyingDomain ha hD
  let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
  let P := ((twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2)).restrictScalars ℝ).compLpL
    2 (volume : Measure Phys)
  let Jδ := E.twoHolePhysicalSmoothMask c R δ
  let wide := ((Jδ.comp (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one)).restrictScalars ℝ).compLpL
    2 (volume : Measure Phys)
  let J₂ := ((E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ).compLpL
    2 (volume : Measure Phys)
  let costs := m2ReceiverCosts Λ d δ Z ζ C D B A M₂ W.χ W.ξ W.ω W.η
  let g := fun e => (costs e).1
  let s := fun e => (costs e).2
  let bill := fun e => m2ReceiverBill Λ d δ D A M₂ W.χ W.ω (g e) (s e)
  let entry := fun e => M2ReceiverEntry (d+2) J gate P cmp wide W.χ W.ω
    (m1TowerSeedSheet (Jδ.restrictScalars ℝ) U [] e) (Y [] e) J₂ N (g e) (s e)
  have paid (e : List (Fin 3)) (len : e.length ≤ 2) (h : entry e) :
      M1TowerTerminal I (d+3) (bill e) (J₂.compLpL 2 volume (m1_box W.χ W.ω (U [] e))) :=
    (finish (fun _ => g e) (fun _ => s e)).1 e len h
  have empty : entry [] := root gate cmp N
  have letter (k : Fin 3) : entry [k] :=
    E.m2_receiver_physical_letter (M₁ := M₁) (A := A) (U := U) (price := bill [])
      hN green c R hδ hL inj sep Q cut hc hR contL inc sel F la d i μ hμ o lg ls U₁ ha hD Y
      W.χ W.ξ W.ω W.η W.sx W.sy isOpen_ball W.sub W.flat (ball 0 (L/2)) W.px isOpen_ball W.xs
      lw hCB he hr lr rr rs fit (by linarith only [pad,hr]) k tail one two unit w read gate cmp N cmpN
      (paid [] (by simp) empty)
  have lower (e : List (Fin 3)) (len : e.length ≤ 1) :
      M1TowerTerminal I (d+3) (bill e) (J₂.compLpL 2 volume (m1_box W.χ W.ω (U [] e))) := by
    apply paid e (Nat.le_succ_of_le len)
    cases e with
    | nil => exact empty
    | cons k e =>
      have h : e = [] := by simpa using len
      subst e
      exact letter k
  refine (finish g s).2 ?_
  intro e len
  cases e with
  | nil => exact empty
  | cons j e =>
    cases e with
    | nil => exact letter j
    | cons k e =>
      have h : e = [] := by simpa using len
      subst e
      exact E.m2_receiver_physical_pair (M₁ := M₁) (A := A) (U := U) (b₀ := r)
        hN green c R hδ hL inj sep Q cut hc hR contL inc sel F la d i μ hμ o lg ls U₁ ha hD Y
        W.ξ W.η W.ω j k W.sx W.sy isOpen_ball W.sub W.flat (ball 0 (L/2)) W.px W.χ isOpen_ball W.xs
        bill lw hCB he hr le_rfl rr rs fit pad W.α W.β W.ax W.ay W.pα W.pβ tail one two w read unit
        gate cmp N cmpN lower

end ThermalCrystals.Ground.GroundCell
