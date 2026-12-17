import ThermalCrystals.Ground.FirstLiftModeColumn
import ThermalCrystals.Ground.FirstLiftSeedColumn
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWindowApply

/-! # Apply the depth-four X-first seed to the physical receiver gain -/

/-! # The exact X-first witnesses in the common window -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity AxisBootstrap
attribute [local instance] InnerProductSpace.complexToReal

variable {H Q E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} {b ε κ A : ℝ} {U : List (Fin 3) → Chart d → H}
local notation "N" => (2*d+3)

open private firstLift_seed_cut_mem from ThermalCrystals.Ground.FirstLiftSeedColumn

/-- Read the actual first-letter graph of the depth-four ordered family.
The same Q supplies the mass of the empty value and each first letter.
The two padding cutoffs are supplied before selecting a letter. -/
theorem FirstLiftOrdered.m1_window_seed (src : FirstLiftOrdered d b b ε κ A U)
    (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (α : Cutoff N) (β : Cutoff 3)
    (ax : tsupport (⇑α) ⊆ ball 0 (b/2)) (ay : tsupport (⇑β) ⊆ ball 0 (b/2))
    (forms : ∀ w : List (Fin 3), w.length ≤ 2 →
      ∃ f : Chart d → Q, MemLp f 2 (volume.restrict (ball 0 (b/2))) ∧
        (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (b/2))] U w) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    (∀ t, M1ModeLetter (ball 0 (b/2)) (ball 0 b) U [] t) ∧
    MemLp (U []) 2 (volume.restrict (ball 0 (b/2))) ∧
    ∀ t : Fin 3, ∃ z : energyGraph N J,
      ∀ᵐ x ∂volume, ⇑(energyValue J z x) =ᵐ[volume] fun y => β y • α x • U [t] (x,y) := by
  intro J
  refine ⟨fun t => (src [] (by simp) t).1,
    (forms [] (by simp)).elim fun f hf => MemLp.ae_eq hf.2 (I.comp_memLp' hf.1),?_⟩
  intro t
  refine (forms [t] (by simp)).elim fun q hq => ?_
  have mt : MemLp (U [t]) 2 (volume.restrict (ball 0 (b/2))) :=
    MemLp.ae_eq hq.2 (I.comp_memLp' hq.1)
  refine (src.seed_first I R α β ax ay t ⟨q,hq⟩).elim fun z hit => ⟨z,?_⟩
  rw [hit]
  exact topZeroSlices_ae (firstLift_seed_cut_mem α β ax ay mt)

end ThermalCrystals.Ground
end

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- The sharp tail is taken at δ. The supplied G1 mode already contains
its own gate and uses its own observation argument. The empty graph
may be read on a larger ball, while the supplied first-letter padding
is used at b without rescaling. -/
theorem m1_window_graph_of_tail (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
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
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) (oG : ℝ)
    {r s M₁ : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (ha : 0 < a) (hD : 1 ≤ D)
    (χ : Cutoff (2*d+3)) (ξ η : Cutoff 3) (sx : tsupport (⇑χ) ⊆ ball 0 L)
    (sy : tsupport (⇑ξ) ⊆ ball 0 L) {Ω : Set Phys} (ho : IsOpen Ω)
    (sub : tsupport (⇑η) ⊆ Ω) (flat : ∀ y ∈ Ω, ξ y = 1) (j k : Fin 3)
    {ε r₂ s₂ oB ρ Csh CB b b₀ : ℝ} (hCB : 0 ≤ CB) (he : ε < 1/2)
    (hb : 0 < b) (bb : b ≤ b₀) (rb : b ≤ r₂) (sb : b ≤ s₂)
    (fit : ‖toCoordCLM S‖ * b < 1/2) (small : L ≤ b/8)
    (α : Cutoff (2*d+3)) (β : Cutoff 3)
    (ax : tsupport (⇑α) ⊆ ball 0 (b/2)) (ay : tsupport (⇑β) ⊆ ball 0 (b/4))
    (px : ∀ x ∈ ball (0 : PartialWaveSpace d) (b/8), α x = 1)
    (py : ∀ y ∈ ball (0 : Phys) (b/8), β y = 1) :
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
    TwoHoleTailCell M c R Z ζ 0 1 1 ε δ r₂ s₂ oB μ ρ Csh CB l hl E hN →
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ oG .one (src z))) U₁ →
    ∀ v₀ : energyGraph (2*d+3) H,
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 b₀ →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b₀ → energyValue H v₀ x y = fine (x,y)) →
    ∃ (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
      (v : energyGraph (2*d+3) H) (f g : Chart d → K),
      MemLp f 2 volume ∧ topZeroOuter f = energyValue V w ∧ f =ᵐ[volume.restrict O] fine ∧
      (∀ t, energyValue V (dw t) = energyGradient V t w) ∧
      MemLp g 2 volume ∧ energyValue H v = topZeroSlices g ∧
      cutColumn η (J.compLpL 2 volume (Y.compLpL 2 volume (energyGradient V j (dw k)))) =
        topZeroOuter g := by
  intro Z ζ mode fine O src I P V J Y T H tail wide v₀ root
  refine (E.firstLift_ordered_mode_form tail hCB he hb rb sb fit d i
    4 (by decide) 0 0 le_rfl (by norm_num) le_rfl zero_le_one).elim fun U hU => ?_
  have base := hU.1
  have ordered := hU.2.1
  have forms := hU.2.2
  have pad : tsupport (⇑β) ⊆ ball (0 : Phys) (b/2) :=
    ay.trans (ball_subset_ball (by linarith))
  have seed := ordered.m1_window_seed I T.toGraph α β ax pad (forms green C Q)
  have order := seed.1
  have mass := seed.2.1
  have first := seed.2.2
  have hB (p : ℕ) : 0 ≤ B p := by
    have unit : ‖yAxis 0‖ = 1 := by simp [yAxis,EuclideanSpace.single,PiLp.norm_single]
    have h := F.bound p (fun _ => yAxis 0) 0
    simpa only [unit,Finset.prod_const_one,mul_one] using (norm_nonneg _).trans h
  have read : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 b →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b → energyValue H v₀ x y = fine (x,y) := by
    filter_upwards [root] with x e hx
    filter_upwards [e (ball_subset_ball bb hx)] with y h hy
    exact h (ball_subset_ball bb hy)
  have raw : U [] =ᵐ[volume.restrict (ball 0 b)] (fun z => E.twoHoleDepthSmoothMask c R δ 4
      (E.twoHoleWeightW1Mul μ c R Z ζ (oB+ρ) .one (mode z))) := base
  refine (E.m1_window_graph_of_x hN green c R
    hδ hL inj sep Q cut hc hr cont inc sel F la d i μ oG lr ls U₁ ha hD hB χ ξ η sx sy ho
    sub flat j k hb (by linarith) (oB+ρ) α β ax pad
    (fun x h => px x (ball_subset_ball small h)) (fun y h => py y (ball_subset_ball small h))
    U order mass wide raw v₀ read first).elim fun w hw => hw.elim fun dw hd =>
    hd.elim fun v hv => hv.elim fun g hg => ?_
  exact ⟨w,dw,v,m1LetterCut α β (U []),g,hg⟩

end ThermalCrystals.Ground.GroundCell
