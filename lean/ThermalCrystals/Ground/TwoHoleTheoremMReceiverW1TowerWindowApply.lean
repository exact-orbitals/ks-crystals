import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWindowGraph
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWindowPadded
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterSameRadius

/-! # The paired receiver graph from the existing X-first sharp rows -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity TopZero
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
attribute [local instance] GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂
local notation "partX" => twoHoleTheoremM_part
open private radius_cut from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterSameRadius

set_option backward.isDefEq.respectTransparency false in
/-- Retain the empty and first graphs used in the paired gain. α,β are
the supplied first-letter padding, χ,ξ,η the supplied gain cutoffs.
Only the plateaux of α,β are needed on the common physical window.
There is no [j,k] graph on the input side. -/
theorem m1_window_graph_of_x (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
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
    (sub : tsupport (⇑η) ⊆ Ω) (flat : ∀ y ∈ Ω, ξ y = 1) (j k : Fin 3)
    {b : ℝ} (hb : 0 < b) (lb : L ≤ b) (oB : ℝ) (α : Cutoff (2*d+3)) (β : Cutoff 3)
    (ax : tsupport (⇑α) ⊆ ball 0 (b/2)) (ay : tsupport (⇑β) ⊆ ball 0 (b/2))
    (px : ∀ x ∈ ball 0 L, α x = 1) (py : ∀ y ∈ ball 0 L, β y = 1)
    (U : List (Fin 3) → Chart d → K) (order : ∀ t, M1ModeLetter (ball 0 (b/2)) (ball 0 b) U [] t)
    (mass : MemLp (U []) 2 (volume.restrict (ball 0 (b/2)))) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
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
    let f := m1LetterCut α β (U [])
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ o .one (src z))) U₁ →
    U [] =ᵐ[volume.restrict (ball 0 b)] (fun z => E.twoHoleDepthSmoothMask c R δ 4
      (E.twoHoleWeightW1Mul μ c R Z ζ oB .one (mode z))) →
    ∀ v₀ : energyGraph (2*d+3) H,
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 b →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b → energyValue H v₀ x y = fine (x,y)) →
    (∀ t : Fin 3, ∃ z : energyGraph (2*d+3) H,
      ∀ᵐ x ∂volume, ⇑(energyValue H z x) =ᵐ[volume] fun y => β y • α x • U [t] (x,y)) →
    ∃ (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
      (v : energyGraph (2*d+3) H) (g : Chart d → K),
      MemLp f 2 volume ∧ topZeroOuter f = energyValue V w ∧ f =ᵐ[volume.restrict O] fine ∧
      (∀ t, energyValue V (dw t) = energyGradient V t w) ∧
      MemLp g 2 volume ∧ energyValue H v = topZeroSlices g ∧
      cutColumn η (J.compLpL 2 volume (Y.compLpL 2 volume (energyGradient V j (dw k)))) =
        topZeroOuter g := by
  intro Z ζ mode fine O src I P V J Y T H f wide raw v₀ read₀ first
  have start : U [] =ᵐ[volume.restrict (ball 0 b)] fine := by
    simpa only [fine,twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^4 = δ/2 by ring,
      E.twoHoleWeightW1Mul_one,ContinuousLinearMap.id_apply] using raw
  have base : U [] =ᵐ[volume.restrict O] fine :=
    ae_mono (Measure.restrict_mono_set volume (ball_subset_ball lb)) start
  have root : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑α) → y ∈ tsupport (⇑β) → energyValue H v₀ x y = U [] (x,y) := by
    have eq := (ae_restrict_iff' measurableSet_ball).mp start
    rw [Measure.volume_eq_prod (PartialWaveSpace d) Phys] at eq
    filter_upwards [read₀,Measure.ae_ae_of_ae_prod eq] with x e h
    by_cases ix : x ∈ tsupport (⇑α)
    · have mx := ball_subset_ball (half_le_self hb.le) (ax ix)
      filter_upwards [e mx,h] with y a t _ iy
      have my := ball_subset_ball (half_le_self hb.le) (ay iy)
      have inside : (x,y) ∈ ball (0 : Chart d) b := by
        rw [mem_ball_zero_iff,Prod.norm_def]
        exact max_lt (mem_ball_zero_iff.mp mx) (mem_ball_zero_iff.mp my)
      exact (a my).trans (t inside).symm
    · exact ae_of_all _ fun _ h => (ix h).elim
  have mf : MemLp f 2 volume := radius_cut α β ax ay mass
  have same : f =ᵐ[volume.restrict O] fine := by
    filter_upwards [ae_restrict_mem measurableSet_ball,base] with z h e
    have hit : ‖z‖ < L := mem_ball_zero_iff.mp h
    have x := px z.1 (mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt hit))
    have y := py z.2 (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt hit))
    change β z.2 • α z.1 • U [] z = fine z
    rw [x,y,one_smul,one_smul,e]
  have pad : tsupport (⇑β) ⊆ ball (0 : Phys) b :=
    ay.trans (ball_subset_ball (half_le_self hb.le))
  refine (m1_window_padded I (physicalEvaluation_injective Q)
    T.toGraph α β measurableSet_ball ax pad U order mf v₀ root first).elim fun w hw =>
    hw.elim fun dw hd => ?_
  refine (E.m1_window_graph hN green c R hδ hL inj sep Q cut hc hr cont inc sel
    F la d i μ o lr ls U₁ ha hD hB χ ξ η sx sy ho sub flat j k wide w f mf hd.1 same dw hd.2).elim
    fun v hv => hv.elim fun g hg => ?_
  exact ⟨w,dw,v,g,mf,hd.1,same,hd.2,hg.1,hg.2.1,hg.2.2⟩

end ThermalCrystals.Ground.GroundCell
