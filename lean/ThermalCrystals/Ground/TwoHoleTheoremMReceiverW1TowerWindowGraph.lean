import ThermalCrystals.Ground.LiftWindowKinematics
import ThermalCrystals.Ground.LiftGraphRead
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWindowLaw
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1WindowTransport
import ThermalCrystals.Ground.LiftScalarTransport
import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseGain

/-! # Apply the sharp receiver law on the common G1 chart -/

/-! # The intermediate δ graph on the common receiver window -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ENNReal Topology
namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary GateKinetic
open private m1_lift_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ}
    {Q : Γ.NormingExteriorForm hn g X Y ((δ/2)/(l:ℝ)) C}
local notation "S" => Λ.supercell l hl

/-- Require the tested equation on Ω only. Its differentiated tests
remain in Ω by m1_first_tensor_on. The physical coefficients
still see the original support of ξ inside the ambient form ball. -/
theorem PhysicalSecondTagFields.m1_graph_from_graded_base_on
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a) (hD : 1 ≤ D) (hK : ∀ d, 0 ≤ K d)
    (Z ζ : ℝ) (d : ℕ) (χ : Cutoff ((2:ℕ)*d+(3:ℕ))) (ξ η : Cutoff 3)
    {Ω : Set Phys} (ho : IsOpen Ω) (dom : Ω ⊆ ball (0 : Phys) a)
    (sub : tsupport (⇑ξ) ⊆ Ω) {O : Set Phys}
    (hO : IsOpen O) (inside : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, ξ y = 1) (j k : Fin 3) :
    let I := Q.evaluation.restrictScalars ℝ
    let J := (twoHoleSmoothMask S n X Y (δ/(l:ℝ))).restrictScalars ℝ
    ∃ A : Q.Carrier →L[ℝ] Q.Carrier, ∃ cmp : I.comp A = J.comp I,
      M1BaseGain (d+1) (by omega) I (physicalEvaluation_injective Q) A J cmp (F.lp 0 Fin.elim0)
        (F.varyingDomain ha hD) Ω (twoHoleKappa Z d) ζ C χ η j k := by
  intro I J
  let b := twoHoleSmoothRep n X Y (δ/(l:ℝ))
  let J' := (twoHoleColumnMult S b).restrictScalars ℝ
  have eq : J = J' := ContinuousLinearMap.ext fun v =>
    (twoHoleColumnMult_smoothRep S n X Y (δ/(l:ℝ)) v).symm
  rw [eq]
  let G := twoHoleSmoothFirstDerivatives S n X Y (δ/(l:ℝ))
  have perm : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q :=
    twoHoleSmoothRep_perm n X Y (δ/(l:ℝ))
  obtain ⟨A,cmp⟩ := m1_lift_weight Q G perm
  have sym : J'.toLinearMap.IsSymmetric := fun u v =>
    congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S b)) u v)
  exact ⟨A, cmp, m1_graded_gain (by omega) I (physicalEvaluation_injective Q) A J' cmp sym
    (F.lp 0 Fin.elim0) (F.lp 1 (Fin.cons (yAxis k) Fin.elim0)) (F.varyingDomain ha hD) ho
    (twoHoleKappa Z d) ζ C χ ξ η hO inside flat j k
    (F.m1_empty_x_graph_on ha hD hK G perm dom ((2:ℕ)*d+(3:ℕ)) ξ sub j k A cmp)
    (F.m1_first_tensor_on ha dom ((2:ℕ)*d+(3:ℕ)) k (b := b) A cmp)⟩

end ThermalCrystals.Ground.GroundCell
end

/-! # Read the two kinetic rows on a single receiver graph -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace ENNReal
universe u

namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space m × Phys

set_option backward.isDefEq.respectTransparency false in
/-- No second kinetic representative is requested. X gradients are
identified after each compact y probe. The y gradients are identified
in the outer column before taking pointwise representatives. -/
theorem m1_window_rows (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (w : energyGraph 3 (energyValue (n := m) I)) :
    let V := energyValue (n := m) I
    let s := energyTransverse V w
    ∃ (q : Z → Q) (dx : Fin m → Z → H) (dy : Fin 3 → Z → H),
      MemLp q 2 volume ∧ (∀ i, MemLp (dx i) 2 volume) ∧ (∀ j, MemLp (dy j) 2 volume) ∧
      HasMixedWeakGradientX (fun z => I (q z)) dx ∧ HasMixedWeakGradientY (fun z => I (q z)) dy ∧
      topZeroOuter (fun z => I (q z)) = energyValue V w ∧
      ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space m)),
        energyTransverse I (s y) x = q (x,y) ∧
        (∀ i, energyGradient I i (s y) x = dx i (x,y)) ∧
        (∀ j, energyGradient V j w y x = dy j (x,y)) := by
  intro V s
  refine (WindowTransport.joint_outer (m := m) I B T w).elim fun r val => ?_
  have ev : energyValue (n := 3) V w = V.compLpL 2 volume s := energyValue_apply V w
  have weak : HasHilbertWeakGradientN ⇑(V.compLpL 2 volume s)
      (fun j => ⇑(energyGradient (n := 3) V j w)) :=
    (congrArg (fun u : Column 3 (Column m H) =>
      HasHilbertWeakGradientN ⇑u (fun j => ⇑(energyGradient (n := 3) V j w))) ev).mp
      (energyValue_gradient (n := 3) V w)
  refine ⟨r.value,r.dx,r.dy,r.mem,r.memX,r.memY,r.weakX,r.weakY,val,?_⟩
  exact WindowKinematics.identify (m := m) (F := ↥(energyGraph m I)) I inj
    (energyTransverse (n := m) I) V (energyGradient (n := m) I) (energyValue_apply I)
    (energyValue_gradient (n := m) I) s (fun j => energyGradient (n := 3) V j w)
    weak r.mem r.memX r.memY r.weakX r.weakY (val.trans ev)

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity TopZero
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
attribute [local instance] GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂
local notation "partX" => twoHoleTheoremM_part

set_option backward.isDefEq.respectTransparency false in
/-- The physical law on the exact window containing the compact X and
receiver tests. Only the empty fine graph value needs chart matching.
Both kinetic rows and the single-gate forcing are recovered here. -/
theorem m1_window_tensor (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C Bd Bs : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (inj : L ≤ greenInjectivityRadius S) (sep : cellPoint S R - cellPoint S c ≠ 0)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (cut : FieldTagCutoffs S) (hc : EqOn cut.χ 1 (closedBall c L))
    (hr : EqOn cut.η 1 (closedBall R L))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (ball 0 L))
    (inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet N₂ (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
        |E.twoHolePotentialIncrement hN' green (cellPoint S c) (cellPoint S R) z q| ≤ Bd)
    (sel : ∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement green (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs)
    {a D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a)
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) (o : ℝ)
    {r s M₁ : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (ha : 0 < a) (hD : 1 ≤ D) (χ : Cutoff (2*d+3))
    (sub : tsupport (⇑χ) ⊆ ball 0 L) (A : Q.Carrier →L[ℝ] Q.Carrier) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let I := Q.evaluation.restrictScalars ℝ
    let P := (E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ
    let V := energyValue (n := 2*d+3) I
    let J := P.compLpL 2 (volume : Measure (PartialWaveSpace d))
    let X := tagCutEnergyMap I (physicalEvaluation_injective Q) χ
    let Y := tagCutMap (H := K) χ
    let cx : V.comp X = Y.comp V := ContinuousLinearMap.ext fun v => cutEnergy_value I χ v
    let hm : 2 < 2*d+3 := by omega
    ∀ cmp : I.comp A = P.comp I,
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ o .one (src z))) U₁ →
    ∀ (w : energyGraph 3 V) (f : Chart d → K), MemLp f 2 volume →
      topZeroOuter f = energyValue V w → f =ᵐ[volume.restrict O] fine →
      let z := transverseMask V X Y cx w
      ReceiverTopOnceTensor V (receiverSeedXField (energyTransverse I) (F.lp 0 Fin.elim0))
        (energyMaskMap I (physicalEvaluation_injective Q) A P cmp) (ball 0 L) z
        (m1CutRhs I hm κ ζ C χ J (energyTransverse V w) z (U₁ [] [])) := by
  intro Z ζ κ mode fine O src I P V J X Y cx hm cmp wide w f mf val base
  have sym : P.toLinearMap.IsSymmetric :=
    ScalarTransport.symmetric (A := E.twoHolePhysicalSmoothMask c R δ)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_twoHoleSmoothMask S N₂ (cellPoint S c) (cellPoint S R) (δ/(l:ℝ))))
  refine m1_window_tensor_of_x I (physicalEvaluation_injective Q) A P cmp sym hm κ ζ C χ
    isOpen_ball sub (ball 0 L) (F.lp 0 Fin.elim0) w (U₁ [] []) ?_
  refine (m1_window_rows I (physicalEvaluation_injective Q) (F.lp 0 Fin.elim0)
    (F.varyingDomain ha hD) w).elim fun q h => h.elim fun dx h => h.elim fun dy h => ?_
  have mq := h.1
  have mx := h.2.1
  have my := h.2.2.1
  have wx := h.2.2.2.1
  have wy := h.2.2.2.2.1
  have ev := h.2.2.2.2.2.1
  have read := h.2.2.2.2.2.2
  let u := fun z => I (q z)
  have mu : MemLp u 2 volume := I.comp_memLp' mq
  have measured : u =ᵐ[volume.restrict O] fine :=
    WindowTransport.match_on I mq ev mf val base
  have law := E.m1_window_law hN green c R hδ hL inj sep Q cut hc hr cont inc sel F la
    d i μ o lr ls U₁ A q dx dy mq mx my cmp wide wx wy measured
  let rhs := m1WindowPoint κ ζ C P (U₁ [] []) u dx dy
  let G := m1WindowRhs I hm κ ζ C J w (U₁ [] [])
  have mc := wide.1.memLp [] [] (by simp) (by simp)
  have mg : MemLp rhs 2 volume := m1_window_point_mem κ ζ C P mc mu mx my
  have rg : ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)),
      G y x = rhs (x,y) := by
    refine m1_window_rhs_ae I P hm κ ζ C w (dx := dx) (dy := dy) mc mu ev ?_
    filter_upwards [read] with y e
    filter_upwards [e] with x h
    exact h.2
  intro φ hs cs small b
  have inside : tsupport φ ⊆ closedBall (0 : Phys) a :=
    small.trans ((ball_subset_ball la).trans ball_subset_closedBall)
  refine m2_top_zero_x_contract F ha A (ball 0 L) hs cs inside q dx dy rhs mq mx my mg
    (energyTransverse V w) (fun j => energyGradient V j w) G ?_ ?_
  · filter_upwards [read,rg] with y e g
    filter_upwards [e,g] with x h r _ _
    exact ⟨h.1,h.2.1,h.2.2,r⟩
  · intro v τ ψ hx ct sx
    refine law v hx ct hs cs ?_
    intro z hz
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp (sx hz.1)) (mem_ball_zero_iff.mp (small hz.2))

set_option backward.isDefEq.respectTransparency false in
/-- The [j,k] varying graph for the intermediate δ mask. The input
dw is the first receiver derivative in the padded fine graph.
The output is the exact pair of column identities used by m1_base_read. -/
theorem m1_window_graph (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C Bd Bs : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (inj : L ≤ greenInjectivityRadius S) (sep : cellPoint S R - cellPoint S c ≠ 0)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (cut : FieldTagCutoffs S) (hc : EqOn cut.χ 1 (closedBall c L))
    (hr : EqOn cut.η 1 (closedBall R L))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (ball 0 L))
    (inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet N₂ (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
        |E.twoHolePotentialIncrement hN' green (cellPoint S c) (cellPoint S R) z q| ≤ Bd)
    (sel : ∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement green (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs)
    {a D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a)
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) (o : ℝ)
    {r s M₁ : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (ha : 0 < a) (hD : 1 ≤ D) (hB : ∀ p, 0 ≤ B p)
    (χ : Cutoff (2*d+3)) (ξ η : Cutoff 3) (sx : tsupport (⇑χ) ⊆ ball 0 L)
    (sy : tsupport (⇑ξ) ⊆ ball 0 L) {Ω : Set Phys} (ho : IsOpen Ω)
    (sub : tsupport (⇑η) ⊆ Ω) (flat : ∀ y ∈ Ω, ξ y = 1) (j k : Fin 3) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let I := Q.evaluation.restrictScalars ℝ
    let P := (E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ
    let V := energyValue (n := 2*d+3) I
    let J := P.compLpL 2 (volume : Measure (PartialWaveSpace d))
    let Y := tagCutMap (H := K) χ
    let T := F.varyingDomain ha hD
    let H := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ o .one (src z))) U₁ →
    ∀ (w : energyGraph 3 V) (f : Chart d → K), MemLp f 2 volume →
      topZeroOuter f = energyValue V w → f =ᵐ[volume.restrict O] fine →
    ∀ dw : Fin 3 → energyGraph 3 V, (∀ t, energyValue V (dw t) = energyGradient V t w) →
    ∃ (v : energyGraph (2*d+3) H) (g : Chart d → K), MemLp g 2 volume ∧
      energyValue H v = topZeroSlices g ∧
      cutColumn η (J.compLpL 2 volume (Y.compLpL 2 volume (energyGradient V j (dw k)))) =
        topZeroOuter g := by
  intro Z ζ κ mode fine O src I P V J Y T H wide w f mf val base dw read
  refine (F.m1_graph_from_graded_base_on (δ := δ) ha hD hB Z ζ d χ ξ η
    isOpen_ball (ball_subset_ball la) sy ho sub flat j k).elim fun A h => h.elim fun cmp gain => ?_
  have eq := E.m1_window_tensor hN green c R hδ hL inj sep Q cut hc hr cont inc sel F la
    d i μ o lr ls U₁ ha hD χ sx A cmp wide w f mf val base
  exact gain w dw read U₁ wide.1 eq

end ThermalCrystals.Ground.GroundCell
