import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterBottom
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerBalance
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformFlux
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1WindowTransport
import ThermalCrystals.Ground.TwoHoleGateTransport
import ThermalCrystals.Ground.LiftScalarTransport
import ThermalCrystals.Ground.LiftGraphTransport

/-! # Local readout of the physical drift on a measured mixed jet -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity
open private mixed_weakX_congr_on from ThermalCrystals.Ground.TwoHoleTheoremMForcingCompatibility
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace
open private LiftRegularity.swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

variable {n p : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys

/-- The drift sees only the real part of the tested derivative. Identify
it directly on the open chart from the base scalar equality, so no
physical pointwise first derivative or new mode witness is needed. -/
theorem m1_window_pair_drift {Y : List (Fin n) → List (Fin 3) → Z → H}
    (jet : IsMixedSobolevJet p 2 Y) (a : H)
    {u : Z → ℂ} {dy : Fin 3 → Z → ℂ} (mu : MemLp u 2 volume)
    (md : ∀ j, MemLp (dy j) 2 volume) (weak : HasMixedWeakGradientY u dy)
    {O : Set Z} (ho : IsOpen O)
    (base : (fun z => inner ℝ (Y [] [] z) a) =ᵐ[volume.restrict O] fun z => (u z).re)
    {X : Set (Space n)} {S : Set Phys} (sub : X ×ˢ S ⊆ O) :
    (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ X → y ∈ S → inner ℝ (Y [] [] (x,y)) a = (u (x,y)).re) ∧
    ∀ i, ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ X → y ∈ S → inner ℝ (Y [] [i] (x,y)) a = (dy i (x,y)).re := by
  have onTest {f g : Z → ℝ} (e : f =ᵐ[volume.restrict O] g) :
      ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ X → y ∈ S → f (x,y) = g (x,y) := by
    rw [EventuallyEq,ae_restrict_iff' ho.measurableSet,Measure.volume_eq_prod] at e
    filter_upwards [Measure.ae_ae_of_ae_prod e] with x h
    filter_upwards [h] with y t hx hy
    exact t (sub ⟨hx,hy⟩)
  refine ⟨onTest (f := fun z => inner ℝ (Y [] [] z) a) (g := fun z => (u z).re) base,?_⟩
  intro i
  let L := innerSLFlip ℝ a
  let C := Complex.reCLM
  let O' : Set (Phys × Space n) := Prod.swap ⁻¹' O
  have op : IsOpen O' := ho.preimage continuous_swap
  have sw : MeasurePreserving Prod.swap (volume : Measure (Phys × Space n))
      (volume : Measure Z) := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have back : MeasurePreserving Prod.swap (volume : Measure Z)
      (volume : Measure (Phys × Space n)) := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have es : (fun z : Phys × Space n => L (Y [] [] z.swap)) =ᵐ[volume.restrict O']
      fun z => C (u z.swap) := by
    rw [EventuallyEq,ae_restrict_iff' op.measurableSet]
    exact sw.quasiMeasurePreserving.ae ((ae_restrict_iff' ho.measurableSet).mp base)
  have scalar := jet.map_clm L
  have grad := weak.map_clm (mu.locallyIntegrable (by norm_num))
    (fun j => (md j).locallyIntegrable (by norm_num)) C
  have line := mixed_weakX_congr_on op
    (mixedWeakY_swap (scalar.weakY [] [] (by simp) (by simp))) (mixedWeakY_swap grad)
    (fun j => (LiftRegularity.swap_lp (scalar.memLp [] [j] (by simp) (by simp))).locallyIntegrable
      (by norm_num))
    (fun j => (LiftRegularity.swap_lp (C.comp_memLp' (md j))).locallyIntegrable (by norm_num))
    es i
  have eq : (fun z => L (Y [] [i] z)) =ᵐ[volume.restrict O] fun z => C (dy i z) := by
    rw [EventuallyEq,ae_restrict_iff' ho.measurableSet]
    exact back.quasiMeasurePreserving.ae ((ae_restrict_iff' op.measurableSet).mp line)
  exact onTest (f := fun z => L (Y [] [i] z)) (g := fun z => C (dy i z)) eq

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap LiftRegularity PhysicalBoundary TopZero GateKinetic Transport
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
open private same_inner from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformFlux

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl

section Source
local notation "n" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S n

/-- Move exactly one sharp gate onto the paired source. -/
theorem m1_uniform_pair_g1 {wt : TwoHoleWeightW1} (Γ : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
    (green : GreenLocalRepresentative S Γ.cell.green) (μ : NeutralSmear) {ρ : ℝ}
    (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ o : ℝ) {δ L r s C : ℝ}
    (hδ : 0 < δ) (lr : L ≤ r) (ls : L ≤ s) (d : ℕ) (i : Fin (2*d+1))
    {U₁ Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K}
    {φ : PartialWaveSpace d → ℝ} {τ : Phys → ℝ}
    (sx : Continuous φ) (cx : HasCompactSupport φ) (st : Continuous τ) (ct : HasCompactSupport τ)
    (sub : tsupport φ ×ˢ tsupport τ ⊆ ball (0 : Chart d) L) (θ Θ : K) :
    let t := wt
    let P := twoHoleColumnMult S (Γ.twoHoleGateRep μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2)
    let src := Γ.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    TopZeroChartJet (d := d) (d+1) C r s (fun z =>
      Γ.twoHoleDepthSmoothMask c R δ 3 (Γ.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one (src z))) U₁ →
    TopZeroChartJet (d := d) (d+1) C r s (fun z =>
      Γ.twoHoleDepthSmoothMask c R δ 2 (Γ.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t (src z))) Y →
    Θ = P (P θ) →
    (pair φ τ (fun z => inner ℂ Θ (U₁ [] [] z))).re =
      inner ℝ (∫ z : Chart d, (φ z.1 * τ z.2) • P (src z)) (P θ) := by
  intro t P src wide tight test
  have same := Γ.m1_mode_g1_words hN green μ hμ c R Z ζ o hδ lr ls d i t
    (U := U₁) (Y := Y) (C := C) wide tight [] [] (by simp) (by simp)
  have base : Y [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)] fun z => P (src z) := by
    filter_upwards [topZero_chart_jet_ball tight lr ls] with z h
    exact h.trans (GateTransport.observe Γ μ hμ c R Z ζ (o+ρ) δ t 2 (src z))
  have mu := wide.1.memLp [] [] (by simp) (by simp)
  refine (m1_tower_pair_test sx cx st ct ((innerSL ℂ Θ).comp_memLp' mu)
    (P.comp_memLp' mu) (fun z => P (src z)) (P θ) ?_ ?_).trans
    (same_inner physicalFluxColumnReal MeasureTheory.L2.innerProductSpace _ _)
  · filter_upwards with x
    filter_upwards with y
    intro _ _
    change @inner ℝ K physicalFluxColumnReal.toInner (P (U₁ [] [] (x,y))) (P θ) =
      (inner ℂ Θ (U₁ [] [] (x,y))).re
    have move (v : K) : inner ℂ Θ v = inner ℂ (P θ) (P v) :=
      (congrArg (fun q => inner ℂ q v) test).trans
        (Γ.m1_letter_gate_pair μ hμ c R Z ζ o hδ t θ v).2.2
    rw [move]
    exact ScalarTransport.read (P θ) _
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (same.trans base)] with z hz
    exact fun x y => hz (sub ⟨x,y⟩)

end Source
end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity TopZero GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
open private same_inner from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformFlux
attribute [local instance] GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
/-- Use the unit rung three and selected rung two on the same product support. -/
theorem m1_uniform_pair_product {wt : TwoHoleWeightW1} (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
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
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (o : ℝ)
    {r s M₁ : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (ha : 0 < a) (hD : 1 ≤ D)

    (U₂ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (χ : Cutoff (2*d+3)) (ξ η : Cutoff 3) (j k : Fin 3)
    {b b₀ : ℝ} (lb : L ≤ b) (lb₀ : L ≤ b₀)
    (sx : tsupport (⇑χ) ⊆ ball 0 L) (sy : tsupport (⇑ξ) ⊆ ball 0 L)
    {Ω : Set Phys} (sub : tsupport (⇑η) ⊆ Ω) (flat : ∀ y ∈ Ω, ξ y = 1)
    (X : Set (PartialWaveSpace d)) (px : ∀ x ∈ X, χ x = 1)
    {p : ℕ} {Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K}
    (meas : IsMixedSobolevJet p 2 Y)
    {D₁ : List (Fin (2*d+3)) → PartialWaveSpace d → Column 3 K} (jet : IsHilbertSobolevJet 1 D₁) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let V := energyValue (n := 2*d+3) I
    let t := wt
    let h := E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2
    let P := twoHoleColumnMult S h
    let P₀ := P.restrictScalars ℝ
    let H := P₀.compLpL 2 (volume : Measure Phys)
    let J₀ := E.twoHolePhysicalSmoothMask c R δ
    let B₁ := fun e => F.lp 1 (Fin.cons (yAxis e) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    let IdK := ContinuousLinearMap.id ℝ K
    let top := cutColumn χ (topZeroSlices (Y [] [j,k]))
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one (src z))) U₁ →
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t (src z))) U₂ →
    Y [] [] =ᵐ[volume.restrict O] (fun z => P (mode z)) →
    ∀ v₀ : energyGraph (2*d+3) J,
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 b₀ →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b₀ → energyValue J v₀ x y = fine (x,y)) →
    ∀ (w : energyGraph 3 V) (f : Chart d → K),
    MemLp f 2 volume → topZeroOuter f = energyValue V w → f =ᵐ[volume.restrict O] fine →
    ∀ (v : energyGraph (2*d+3) J) (q : List (Fin 3) → Chart d → Q.Carrier),
    MemLp (q []) 2 (volume.restrict (ball 0 b)) →
    (fun z => I (q [] z)) =ᵐ[volume.restrict O] (fun z => J₀ (fine z)) →
    M1WindowFormRead I T.toGraph χ ξ η Ω j k q v →
    H.compLpL 2 volume (energyValue J v) = m1_box χ η (Y [] [j,k]) →
    H.compLpL 2 volume (energyValue J v) = jetColumn (D₁ []) →
    ∀ (A : T.Carrier →L[ℝ] T.Carrier) (Lq : Q.Carrier →L[ℝ] Q.Carrier),
      J.comp A = H.comp J → H.toLinearMap.IsSymmetric →
      (∀ z, Q.evaluation (Lq z) = P (Q.evaluation z)) →
    let L₁ := Lq.compLpL 2 (volume : Measure Phys)
    let u := fun e => L₁.compLpL 2 volume (topZeroSlices (m1LetterCut χ η (q e)))
    ∀ g : Fin 3 → Column (2*d+3) (energyGraph 3 IdK),
      (∀ e, (energyValue (n := 3) IdK).compLpL 2 volume (g e) = cutColumn χ (topZeroSlices (Y [] [e]))) →
      let drift := ∑ e, (m1DriftStep IdK ζ e k).compLpL 2 volume (g e)
      M1ModeProduct κ (C+ζ^2/2) I T.toGraph A η j X (energyTransverse J v) D₁
        (topZeroSlices (U₂ [] [j,k])) drift top B₂ (B₁ k) (B₁ j) (u []) (u [j]) (u [k]) := by
  intro Z ζ κ mode fine O src I T J V t h P P₀ H J₀ B₁ B₂ IdK top wide tight field
    v₀ read₀ w f mf val same v q mq root projected box kin A Lq cmp sym act L₁ u
  have inside : tsupport (⇑η) ⊆ ball (0 : Phys) L := by
    intro y hy
    apply sy
    by_contra no
    exact one_ne_zero ((flat y (sub hy)).symm.trans (image_eq_zero_of_notMem_tsupport no))
  have supp : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O := by
    intro z hz
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp (sx hz.1)) (mem_ball_zero_iff.mp (inside hz.2))
  have dom : X ×ˢ tsupport (⇑η) ⊆ O := by
    intro z hz
    refine supp ⟨?_,hz.2⟩
    by_contra no
    exact one_ne_zero ((px _ hz.1).symm.trans (image_eq_zero_of_notMem_tsupport no))
  have hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a := fun z hz =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans ((mem_ball_zero_iff.mp hz).le.trans la))
  refine (WindowTransport.select I (physicalEvaluation_injective Q)
    (F.lp 0 Fin.elim0) T w).elim fun row => ?_
  have read := row.read mf val same
  refine F.m1_uniform_mode_product_of_flux (wt := wt) (Y := U₂) (Cy := M₁) hN μ hμ c R Z ζ o hδ ha hD d i j k χ η X px lr ls dom D₁
    (fun e => Y [] [e]) (fun e => meas.memLp [] [e] (by simp) (by simp)) top
    (u []) (u [j]) (u [k]) tight v A cmp ?_
  intro φ hs cφ hφ bφ ψ ht cψ θ z v' q' τ
  have plateau : ∀ x ∈ tsupport φ, χ x = 1 := fun x hx => px x (hφ hx)
  have support : tsupport φ ×ˢ tsupport (⇑η) ⊆ O := fun _ e => dom ⟨hφ e.1,e.2⟩
  let Θ := Lq (Lq θ)
  have tested : Q.evaluation Θ = P (P (Q.evaluation θ)) :=
    (act (Lq θ)).trans (congrArg P (act θ))
  have gate := E.m1_letter_gate_pair μ hμ c R Z ζ o hδ t (Q.evaluation θ)
  have fix : Q.evaluation Θ = J₀ (Q.evaluation Θ) := by
    rw [tested]
    exact (gate 0).1
  have bottom := E.m1_letter_bottom hN green c R hδ hL inj sep Q cut hc hr cont inc sel F ha hD la
    d i μ ρ o lb₀ lr ls U₁ (M₁ := M₁) wide row.value
    (row.mem.mono_measure Measure.restrict_le_self) read v₀ read₀ Θ fix
  refine bottom.elim fun U hU => hU.elim fun W hW => hW.elim fun dx hdx => hdx.elim fun dy h => ?_
  have mu := h.1
  have mw := h.2.1
  have mx := h.2.2.1
  have my := h.2.2.2.1
  have wx := h.2.2.2.2.1
  have wy := h.2.2.2.2.2.1
  have scalar := h.2.2.2.2.2.2.1
  have measured := h.2.2.2.2.2.2.2.1
  have law := h.2.2.2.2.2.2.2.2
  have base : (fun x => @inner ℝ K physicalFluxColumnReal.toInner (Y [] [] x) (P (I θ)))
      =ᵐ[volume.restrict O] fun x => (U x).re := by
    filter_upwards [field,scalar] with x e eq
    have move : U x = inner ℂ (P (I θ)) (P (mode x)) :=
      eq.trans ((congrArg (fun a => inner ℂ a (J₀ (mode x))) tested).trans (gate (mode x)).2.1)
    rw [move,e]
    exact ScalarTransport.read (P (I θ)) _
  have drift := m1_window_pair_drift (H := K) (X := tsupport φ) («S» := tsupport (⇑η)) meas (P (I θ))
    mu my wy isOpen_ball base support
  have mass := drift.1
  have edges := drift.2
  have st : ContDiff ℝ ∞ τ := yTestDerivative_smooth k (yTestDerivative_smooth j (η.contDiff.mul ht))
  have cm : HasCompactSupport (⇑η * ψ) := cψ.mul_left
  have ct : HasCompactSupport τ := (cm.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have sj : tsupport (yTestDerivative j (⇑η * ψ)) ⊆ tsupport (⇑η) :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tsupport_mul_subset_left
  have sk : tsupport τ ⊆ tsupport (⇑η) := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sj
  have chart : tsupport φ ×ˢ tsupport τ ⊆ O := fun _ e => support ⟨e.1,sk e.2⟩
  have eq := law φ τ hs cφ st ct chart
  have force := E.m1_uniform_pair_g1 (wt := wt) (U₁ := U₁) (Y := U₂) (C := M₁) hN green μ hμ c R Z ζ o hδ lr ls d i hs.continuous cφ
    st.continuous ct chart (I θ) (Q.evaluation Θ) wide tight tested
  have absorb (x : Chart d) : J₀ (fine x) = J₀ (mode x) :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
      (show 2*(δ/2) ≤ δ by linarith) (mode x)
  have reg := F.m1_window_pair_form ha T.toGraph A
    (E.twoHoleGateFirst μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2)
    (E.twoHoleGateRep_perm μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2) Lq act χ ξ η j k
    (sx.trans (ball_subset_ball lb)) (sy.trans (ball_subset_ball lb)) measurableSet_ball hy supp
    (inside.trans (ball_subset_ball la)) sub flat hs cφ plateau ht cψ θ J₀
    (GateTransport.absorb E μ hμ c R Z ζ (o+ρ) hδ t) fine mode absorb U W mw scalar measured q mq
    root cmp v projected
  have action : I.comp Lq = P₀.comp I := ContinuousLinearMap.ext act
  have bal := m1_tower_pair_balance (by omega : 2 < 2*d+3) κ ζ C j k χ η I
    (physicalEvaluation_injective Q) T.toGraph (F.lp 0 Fin.elim0) B₂ (B₁ k) (B₁ j)
    T.represents A Lq P₀ action hs cφ plateau ht cψ θ mu mx my wx wy meas jet
    (fun x => P (src x)) (fun x => m3ReceiverForm F Θ x.2 (W x))
    (fun x => inner ℂ (Q.evaluation Θ) (U₁ [] [] x)) (u []) (u [j]) (u [k])
    cmp sym v box kin mass edges eq
    (force.trans (same_inner MeasureTheory.L2.innerProductSpace physicalFluxColumnReal _ _)) reg
  simp only [same_inner physicalFluxColumnReal MeasureTheory.L2.innerProductSpace] at bal
  exact bal

end ThermalCrystals.Ground.GroundCell
