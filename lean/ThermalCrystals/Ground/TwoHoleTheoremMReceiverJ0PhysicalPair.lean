import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PairMeasure
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PairEntry
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLowerCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLower
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Form
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PairCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstJoin
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformPairProduct

/-! # The physical paired word in the unweighted J₀ rectangle -/

/-! # Align a lower ordered preimage with its mixed unit jet -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity AxisBootstrap
attribute [local instance] InnerProductSpace.complexToReal

variable {H Q : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    {d : ℕ} {b ε κ A : ℝ} {U : List (Fin 3) → Chart d → H}
local notation "N" => (2*d+3)

open private firstLift_seed_cut from ThermalCrystals.Ground.FirstLiftSeedLetter
open private firstLift_seed_cut_mem from ThermalCrystals.Ground.FirstLiftSeedColumn
open private LiftRegularity.m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

/-- For a single letter use the ordered y law of the depth-three
unit family. The mixed unit jet is the retained first lift. Both
are read only on the product support. -/
theorem FirstLiftOrdered.m1_window_lower_read (src : FirstLiftOrdered d b b ε κ A U)
    (I : Q →L[ℝ] H) (χ : Cutoff N) (η : Cutoff 3)
    (sx : tsupport (⇑χ) ⊆ ball 0 (b/2)) (sy : tsupport (⇑η) ⊆ ball 0 (b/2))
    {O : Set (Chart d)} (ho : MeasurableSet O) (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    {p : ℕ} {X : List (Fin N) → List (Fin 3) → Chart d → H}
    (unit : IsMixedSobolevJet p 2 X) (base : X [] [] =ᵐ[volume.restrict O] U [])
    (e : List (Fin 3)) (he : e.length ≤ 1)
    {q : Chart d → Q} (mq : MemLp q 2 (volume.restrict (ball 0 (b/2))))
    (eval : (fun z => I (q z)) =ᵐ[volume.restrict (ball 0 (b/2))] U e) :
    (I.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (topZeroSlices (m1LetterCut χ η q)) =
      m1_box χ η (X [] e) := by
  let R := firstLiftFluxRow χ η q
  let S := firstLiftFluxRow χ η (U e)
  let I₃ := I.compLpL 2 (volume : Measure Phys)
  have mu : MemLp (U e) 2 (volume.restrict (ball 0 (b/2))) :=
    (I.comp_memLp' mq).ae_eq eval
  have mass := firstLift_seed_cut_mem χ η sx sy mu
  have read : I₃.compLpL 2 volume R = S := by
    apply Lp.ext
    filter_upwards [I₃.coeFn_compLpL R,firstLift_seed_cut I χ η sx sy mq eval mass] with x h ex
    exact h.trans ex
  have rep : ∀ᵐ x ∂volume, ⇑(S x) =ᵐ[volume] fun y => η y • χ x • U e (x,y) :=
    topZeroSlices_ae mass
  have same : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → X [] [] (x,y) = U [] (x,y) := by
    rw [EventuallyEq,ae_restrict_iff' ho,Measure.volume_eq_prod] at base
    filter_upwards [Measure.ae_ae_of_ae_prod base] with x h
    filter_upwards [h] with y t hx hy
    exact t (sub ⟨hx,hy⟩)
  refine read.trans ?_
  cases e with
  | nil =>
    apply Lp.ext
    filter_upwards [rep,same,LiftRegularity.m1_box_ae χ η (unit.memLp [] [] (by simp) (by simp))]
      with x a r h
    apply Lp.ext
    filter_upwards [a,r,h] with y v s t
    rw [v,t]
    by_cases hx : x ∈ tsupport (⇑χ)
    · by_cases hy : y ∈ tsupport (⇑η)
      · rw [s hx hy]
      · simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero]
  | cons i e =>
    have empty : e = [] := by simpa using he
    subst e
    have pad : tsupport (⇑η) ⊆ ball (0 : Phys) b := by
      intro y hy
      have h := mem_ball_zero_iff.mp (sy hy)
      exact mem_ball_zero_iff.mpr (by linarith [norm_nonneg y])
    exact m1_tower_letter_value χ η measurableSet_ball sx pad U i (src [] (by simp) i).1
      unit same S rep

end ThermalCrystals.Ground
end

/-! # Signed form contribution on the actual varying receiver graph -/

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

set_option maxHeartbeats 400000 in
/-- Read the three negative terms on the same form domain as the
empty row. The sole second-order form coefficient acts on []. -/
theorem PhysicalSecondTagFields.m2_receiver_pair_forms
    {hn : M.q*l^3 = N₂+2} {green : GreenLocalRepresentative S E.cell.green}
    {c R : Phys} {δ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D) :
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let V := (energyTransverse (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let K := (E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ
    let K₃ := K.compLpL 2 (volume : Measure Phys)
    ∀ (A : T.Carrier →L[ℝ] T.Carrier), J.comp A = K₃.comp J →
    ∃ L : Q.Carrier →L[ℝ] Q.Carrier, I.comp L = K.comp I ∧
      ∀ (m p : ℕ) (j k : Fin 3) (u uj uk : Column m (Column 3 Q.Carrier))
        (price : List (Fin 3) → ℝ),
        let L₃ := L.compLpL 2 (volume : Measure Phys)
        let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
        let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
        TopZeroHasRows p (L₃.compLpL 2 volume u) (fun _ => price []) →
        TopZeroHasRows p (L₃.compLpL 2 volume uj) (fun _ => price [j]) →
        TopZeroHasRows p (L₃.compLpL 2 volume uk) (fun _ => price [k]) →
        TopZeroHasRows p (A.adjoint.compLpL 2 volume (m1FormTerms V B₂ (B₁ k) (B₁ j) u uj uk))
          (fun _ => Real.sqrt D * B 2 * price [] +
            Real.sqrt D * B 1 * price [j] + Real.sqrt D * B 1 * price [k]) := by
  intro I T J V K K₃ A gate
  refine (F.m2_receiver_form ha hD A gate).elim fun L hL => ⟨L,hL.1,?_⟩
  have move := hL.2
  intro m p j k u uj uk price L₃ B₁ B₂ hu hj hk
  have pos (r : ℕ) : 0 ≤ B r := by
    have unit : ‖yAxis 0‖ = 1 := by simp [yAxis,EuclideanSpace.single,PiLp.norm_single]
    have t := F.bound r (fun _ => yAxis 0) 0
    simpa only [unit,Finset.prod_const_one,mul_one] using (norm_nonneg _).trans t
  have send₂ : A.adjoint.compLpL 2 volume ((m1FormFlux V B₂).compLpL 2 volume u) =
      (m1FormFlux V B₂).compLpL 2 volume (L₃.compLpL 2 volume u) :=
    move m 2 (by decide) (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0)) u
  have send₁ (i : Fin 3) (x : Column m (Column 3 Q.Carrier)) :
      A.adjoint.compLpL 2 volume ((m1FormFlux V (B₁ i)).compLpL 2 volume x) =
        (m1FormFlux V (B₁ i)).compLpL 2 volume (L₃.compLpL 2 volume x) :=
    move m 1 one_pos (Fin.cons (yAxis i) Fin.elim0) x
  have terms : A.adjoint.compLpL 2 volume (m1FormTerms V B₂ (B₁ k) (B₁ j) u uj uk) =
      m1FormTerms V B₂ (B₁ k) (B₁ j) (L₃.compLpL 2 volume u) (L₃.compLpL 2 volume uj)
        (L₃.compLpL 2 volume uk) := by
    unfold m1FormTerms
    exact (map_sub _ _ _).trans (congrArg₂ (· - ·)
      ((map_sub _ _ _).trans (congrArg₂ (· - ·)
        ((map_neg _ _).trans (congrArg Neg.neg send₂)) (send₁ k uj)))
      (send₁ j uk))
  exact (congrArg (fun x => TopZeroHasRows p x _) terms).mpr
    (F.m1_form_rows ha hD pos j k hu hj hk)

end ThermalCrystals.Ground.GroundCell
end

/-! # Recover the exact paid pair predecessors after both gates -/

noncomputable section
open MeasureTheory Set Filter
namespace ThermalCrystals.Ground.LiftRegularity

variable {n p a : ℕ} {Q H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The first mask disappears only on the evaluated inner read.
The two Q operators remain distinct on the actual signed test. -/
theorem m2_receiver_pair_lower (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (χ₀ χ : Cutoff n) (η : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ₀), χ x = 1)
    {O : Set (Space n × Phys)} (ho : IsOpen O) (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (P K : H →L[ℝ] H) (M L : Q →L[ℝ] Q) (act : I.comp M = P.comp I)
    (gate : I.comp L = K.comp I) (pass : ∀ z, K (P z) = K z)
    {X : List (Fin n) → List (Fin 3) → Space n × Phys → H} (jet : IsMixedSobolevJet a 2 X)
    (e : List (Fin 3)) (he : e.length ≤ 1) (u : Column n (Column 3 Q)) {C : ℝ} :
    let I₃ := I.compLpL 2 (volume : Measure Phys)
    let M₃ := M.compLpL 2 (volume : Measure Phys)
    let L₃ := L.compLpL 2 (volume : Measure Phys)
    let K₃ := K.compLpL 2 (volume : Measure Phys)
    I₃.compLpL 2 volume u = m1_box χ η (X [] e) →
    M1TowerTerminal I p C (K₃.compLpL 2 volume (m1_box χ₀ η (X [] e))) →
    TopZeroHasRows p (L₃.compLpL 2 volume (cutColumn χ₀ (M₃.compLpL 2 volume u))) (fun _ => C) := by
  intro I₃ M₃ L₃ K₃ read paid
  have action : I.comp (L.comp M) = K.comp I := by
    apply ContinuousLinearMap.ext
    intro z
    change I (L (M z)) = K (I z)
    exact (show I (L (M z)) = K (I (M z)) from DFunLike.congr_fun gate (M z)).trans
      ((congrArg K (show I (M z) = P (I z) from DFunLike.congr_fun act z)).trans (pass (I z)))
  have lift : L₃.comp M₃ = (L.comp M).compLpL 2 volume :=
    ContinuousLinearMap.ext (fun v => fiber_comp M L v)
  rw [cutColumn_compLp,fiber_comp M₃ L₃,lift]
  exact m1_window_lower_cost I inj χ₀ χ η flat ho sub K K (L.comp M) action
    jet jet Filter.EventuallyEq.rfl e he u read paid

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity TopZero GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
attribute [local instance] GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂

open scoped BoundedContinuousFunction
open private m1_lift_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate

set_option maxHeartbeats 400000 in
/-- Use the original signed product on the 2B paired seed. Only
the terminal costs of [] and the two first letters are required. -/
theorem m2_receiver_physical_pair (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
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
    (sx : tsupport (⇑χ) ⊆ ball 0 L) (sy : tsupport (⇑ξ) ⊆ ball 0 L)
    {Ω : Set Phys} (ho : IsOpen Ω) (sub : tsupport (⇑η) ⊆ Ω) (flat : ∀ y ∈ Ω, ξ y = 1)
    (X : Set (PartialWaveSpace d)) (px : ∀ x ∈ X, χ x = 1)
    (χ₀ : Cutoff (2*d+3)) (xo : IsOpen X) (xs : tsupport (⇑χ₀) ⊆ X)
    (price : List (Fin 3) → ℝ) {A rW : ℝ} (lw : L ≤ rW)
    {U : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K}
    {ε r₂ s₂ oB Csh CB b b₀ : ℝ} (hCB : 0 ≤ CB) (he : ε < 1/2)
    (hb : 0 < b) (bb : b ≤ b₀) (rb : b ≤ r₂) (sb : b ≤ s₂)
    (fit : ‖toCoordCLM S‖ * b < 1/2) (small : L ≤ b/8)
    (α : Cutoff (2*d+3)) (β : Cutoff 3)
    (ax : tsupport (⇑α) ⊆ ball 0 (b/2)) (ay : tsupport (⇑β) ⊆ ball 0 (b/4))
    (pα : ∀ x ∈ ball (0 : PartialWaveSpace d) (b/8), α x = 1)
    (pβ : ∀ y ∈ ball (0 : Phys) (b/8), β y = 1) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let J₀ := E.twoHolePhysicalSmoothMask c R δ
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let W := fun t => E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t
    let wide := fun t => (J₀.comp (W t)).restrictScalars ℝ
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2)
    let H := (P.restrictScalars ℝ).compLpL 2 (volume : Measure Phys)
    let K₂ := (E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ
    let J₂ := K₂.compLpL 2 (volume : Measure Phys)
    let κ := twoHoleKappa Z d
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let shift := C+ζ^2/2
    let cost := fun _ : List (Fin (2*d+3)) => Real.sqrt D * B 2 * price [] +
      Real.sqrt D * B 1 * price [j] + Real.sqrt D * B 1 * price [k]
    TwoHoleTailCell M c R Z ζ 0 1 1 ε δ r₂ s₂ oB μ ρ Csh CB l hl E hN →
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (W .one (src z))) U₁ →
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (W .one (src z))) U₂ →
    ∀ v₀ : energyGraph (2*d+3) J,
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 b₀ →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b₀ → energyValue J v₀ x y = fine (x,y)) →
    TopZeroChartJet (d := d) (d+3) A rW rW (fun z => J₀ (mode z)) U →
    ∀ (gate : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp gate = H.comp J),
    ∀ N : T.Carrier →L[ℝ] T.Carrier, J.comp N = J₂.comp J →
    (∀ e : List (Fin 3), e.length ≤ 1 →
      M1TowerTerminal I (d+3) (price e) (J₂.compLpL 2 volume (m1_box χ₀ η (U [] e)))) →
    M2ReceiverEntry (d+2) J gate H cmp ((wide .one).compLpL 2 volume) χ₀ η
      (fun z => J₀ (U [] [j,k] z)) (U₂ [] [j,k]) J₂ N
      (m2ReceiverPairCost χ₀ χ η j k κ ζ shift A)
      (m1TowerDualCost (d+2) χ₀ χ η j k ζ D A cost) := by
  intro Z ζ mode J₀ fine O I T J W wide P H K₂ J₂ κ src shift cost
    tail one two v₀ read₀ unit gate cmp N cmpN lower
  refine (E.m1_window_paired_of_tail (M₁ := M₁) hN green c R hδ hL inj sep Q cut hc hr cont inc
      sel F la d i μ (o+ρ) lr ls U₁ ha hD χ ξ η sx sy ho sub flat j k hCB he hb bb rb sb fit
      small α β ax ay pα pβ tail one v₀ read₀).elim fun w h₁ => h₁.elim fun dw h₂ =>
    h₂.elim fun v h₃ => h₃.elim fun f h₄ => h₄.elim fun g h₅ => ?_
  have mf := h₅.1
  have val := h₅.2.1
  have same := h₅.2.2.1
  have grad := h₅.2.2.2.1
  have mg := h₅.2.2.2.2.1
  have ex := h₅.2.2.2.2.2.1
  have ey := h₅.2.2.2.2.2.2.1
  refine h₅.2.2.2.2.2.2.2.elim fun Rv h₆ => h₆.elim fun q h₇ => ?_
  have ordered := h₇.1
  have mq := h₇.2.1
  have q₀ := h₇.2.2.1
  have lb : L ≤ b/2 := by linarith only [small,hb]
  have lb₀ : L ≤ b₀ := by linarith only [small,hb,bb]
  have inside : tsupport (⇑η) ⊆ ball (0 : Phys) L := by
    intro y hy
    apply sy
    refine Classical.byContradiction fun no => ?_
    exact one_ne_zero ((flat y (sub hy)).symm.trans (image_eq_zero_of_notMem_tsupport no))
  have supp : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O := by
    intro z h
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp (sx h.1)) (mem_ball_zero_iff.mp (inside h.2))
  have base : U [] [] =ᵐ[volume.restrict O] (fun z => J₀ (mode z)) :=
    topZero_chart_jet_ball unit lw lw
  have zero : (fun z => I (q [] z)) =ᵐ[volume.restrict O] Rv [] :=
    ae_mono (Measure.restrict_mono_set volume (ball_subset_ball lb)) (mq [] (by simp)).2
  have raw : U [] [] =ᵐ[volume.restrict O] Rv [] := by
    filter_upwards [base,q₀,zero] with z a₀ a₁ a₂
    have abs : J₀ (fine z) = J₀ (mode z) :=
      E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
        (show 2*(δ/2) ≤ δ by linarith only [hδ]) (mode z)
    exact a₀.trans (abs.symm.trans (a₁.symm.trans a₂))
  have pm := E.m2_receiver_pair_measure (A := A) (U := U) hN c R hδ lw F ha hD d i μ hμ o
    χ η j k supp unit w (dw k) v f g mf val same (grad k) mg ex ey
  have pass := pm.1
  have meas := pm.2.1
  have cap := pm.2.2.1
  have rad := pm.2.2.2.1
  have srcBase := pm.2.2.2.2.1
  have left := pm.2.2.2.2.2.1
  have box := pm.2.2.2.2.2.2.1
  refine pm.2.2.2.2.2.2.2.elim fun D₁ hD₁ => ?_
  have jet := hD₁.1
  have kin := hD₁.2
  let h := E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2
  refine (m1_lift_weight Q (E.twoHoleGateFirst μ hμ c R Z ζ (o+ρ) 0 0 δ 2)
    (E.twoHoleGateRep_perm μ hμ c R Z ζ (o+ρ) 0 0 δ 2)).elim fun Lq act => ?_
  have action (z : Q.Carrier) : Q.evaluation (Lq z) = P (Q.evaluation z) :=
    DFunLike.congr_fun act z
  have sym₀ : (P.restrictScalars ℝ).toLinearMap.IsSymmetric := fun x y =>
    congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S h)) x y)
  have sym : H.toLinearMap.IsSymmetric := fun x y =>
    symmetric_column_pair (n := 3) (P.restrictScalars ℝ) sym₀ x y
  have law := E.m1_uniform_pair_product (wt := .one) (M₁ := M₁) hN green c R hδ hL inj sep Q cut hc hr
    cont inc sel F la d i μ hμ o lr ls U₁ ha hD U₂ χ ξ η j k lb lb₀ sx sy sub flat
    X px meas jet one two srcBase v₀ read₀ w f mf val same v q (mq [] (by simp)).1 q₀ h₇.2.2.2.2 box kin
    gate Lq cmp sym action
  refine (F.m2_receiver_pair_forms ha hD N cmpN).elim fun L₂ hL => ?_
  have act₂ := hL.1
  have move := hL.2
  let L₁ := Lq.compLpL 2 (volume : Measure Phys)
  let u := fun t => L₁.compLpL 2 volume (topZeroSlices (m1LetterCut χ η (q t)))
  let L₃ := L₂.compLpL 2 (volume : Measure Phys)
  have absorb (z : K) : K₂ (P z) = K₂ z :=
    (congrArg K₂ (pass z)).trans (E.twoHolePhysicalSmoothMask_comp_of_two_le c R
      (by positivity : 0 < 2*δ) (show 2*(2*δ) ≤ 8*δ by linarith only [hδ]) z)
  have rows (e : List (Fin 3)) (he' : e.length ≤ 1) :
      TopZeroHasRows (d+3) (L₃.compLpL 2 volume (cutColumn χ₀ (u e))) (fun _ => price e) := by
    have short : e.length ≤ 2 := by omega
    have hit := ordered.m1_window_lower_read I χ η (sx.trans (ball_subset_ball lb))
      (inside.trans (ball_subset_ball lb)) measurableSet_ball supp unit.1 raw e he'
      (mq e short).1 (mq e short).2
    exact m2_receiver_pair_lower I (physicalEvaluation_injective Q) χ₀ χ η
      (fun x hx => px x (xs hx)) isOpen_ball supp (P.restrictScalars ℝ) K₂ Lq L₂ act act₂ absorb
      unit.1 e he' (topZeroSlices (m1LetterCut χ η (q e))) hit (lower e he')
  have forms := move (2*d+3) (d+3) j k (cutColumn χ₀ (u [])) (cutColumn χ₀ (u [j]))
    (cutColumn χ₀ (u [k])) price (rows [] (by simp)) (rows [j] (by simp)) (rows [k] (by simp))
  have nk : ‖K₂‖ ≤ 1 := by
    unfold K₂
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  have hi : ‖I‖ ≤ 1 := by
    unfold I
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact Q.contractive
  let B₁ := fun e => F.lp 1 (Fin.cons (yAxis e) Fin.elim0)
  let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
  exact m2_receiver_pair_entry (m := d) (C := A) (s := cost) (by omega : 2 < 2*d+3)
    κ ζ shift χ₀ χ η (fun x hx => px x (xs hx)) j k I hi T.toGraph
    (F.graph_norms ha hD).1 gate H ((wide .one).compLpL 2 volume) sym xo xs
    B₂ (B₁ k) (B₁ j) (u []) (u [j]) (u [k]) (fun z => J₀ (U [] [j,k] z)) (U₂ [] [j,k])
    meas cap rad (physicalEvaluation_injective Q) K₂ nk N L₂ act₂ cmpN cmp v left box forms jet kin law

end ThermalCrystals.Ground.GroundCell
