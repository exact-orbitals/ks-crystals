import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0LetterCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Form
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLowerCost
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetterGraph
import ThermalCrystals.Ground.FirstLiftModeColumn
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Retest

/-! # The physical first receiver derivative on the J₀ window -/

/-! # Evaluate the inner form action on the original signed predecessor -/

/-! # Pay the cut empty Q column in the singleton product -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

variable {n p : ℕ} {H Q E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys
local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- The flux column uses the inner receiver cutoff but the padded X
cutoff. At the final X cutoff the empty terminal estimate applies to
this exact Q column by evaluation injectivity. -/
theorem m1_window_letter_paid (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (K : H →L[ℝ] H) (χ ξ : Cutoff n) («ω» : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    {L : ℝ} (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ ball (0 : Z) L)
    {g : Z → Q} {u : Z → H} (mg : MemLp (m1LetterCut ξ «ω» g) 2 volume)
    (mu : MemLp u 2 volume)
    (base : (fun z => I (g z)) =ᵐ[volume.restrict (ball 0 L)] (fun z => K (u z)))
    {C : ℝ} (paid : M1TowerTerminal I p C
      ((K.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (m1_box χ «ω» u))) :
    TopZeroHasRows p (cutColumn χ (topZeroSlices (m1LetterCut ξ «ω» g))) (fun _ => C) := by
  apply m1_window_lower_rows I inj paid
  let v := topZeroSlices (m1LetterCut ξ «ω» g)
  let t := cutColumn χ v
  rw [EventuallyEq,ae_restrict_iff' measurableSet_ball,Measure.volume_eq_prod] at base
  let I₃ := I.compLpL 2 (volume : Measure Phys)
  have eval : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      I₃.compLpL 2 volume t x y = I (t x y) := by
    filter_upwards [I₃.coeFn_compLpL t] with x hx
    change I₃.compLpL 2 volume t x = I₃ (t x) at hx
    rw [hx]
    exact I.coeFn_compLpL (t x)
  apply Lp.ext
  filter_upwards [eval,topZero_double_map_ae K (m1_box χ «ω» u),
    cutColumn_ae χ v,topZeroSlices_ae mg,m1_box_ae χ «ω» mu,Measure.ae_ae_of_ae_prod base]
    with x a b h e r hit
  apply Lp.ext
  filter_upwards [a,b,Lp.coeFn_smul (χ x) (v x),e,r,hit] with y l m z f q a₀
  have value : t x y = χ x • v x y :=
    (congrArg (fun f : Column 3 Q => f y) h).trans z
  change v x y = «ω» y • ξ x • g (x,y) at f
  refine l.trans (Eq.trans ?_ m.symm)
  rw [value,f,q,map_smul,map_smul,map_smul,map_smul,map_smul]
  by_cases hx : x ∈ tsupport (⇑χ)
  · by_cases hy : y ∈ tsupport (⇑«ω»)
    · have into : x ∈ tsupport (⇑ξ) :=
        subset_tsupport (⇑ξ) (show ξ x ≠ 0 by rw [flat x hx]; exact one_ne_zero)
      have same : I (g (x,y)) = K (u (x,y)) := a₀ (sub ⟨into,hy⟩)
      rw [flat x hx,one_smul,same,smul_comm]
    · simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul,smul_zero]
  · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero]

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {H Q : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
local notation "Z" => Space n × Phys

/-- Only the evaluated predecessor is priced. The form action L may
depend on the cell and does not enter the ordered bound. -/
theorem m2_receiver_letter_paid (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (P K : H →L[ℝ] H) (L : Q →L[ℝ] Q) (act : I.comp L = K.comp I)
    (pass : ∀ z, K (P z) = K z)
    (χ ξ : Cutoff n) (ω : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    {r : ℝ} (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑ω) ⊆ ball (0 : Z) r)
    {g : Z → Q} {u : Z → H} (mg : MemLp (m1LetterCut ξ ω g) 2 volume)
    (mu : MemLp u 2 volume)
    (base : (fun z => I (g z)) =ᵐ[volume.restrict (ball 0 r)] (fun z => P (u z)))
    {C : ℝ} (paid : M1TowerTerminal I p C
      ((K.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (m1_box χ ω u))) :
    TopZeroHasRows p ((L.compLpL 2 (volume : Measure Phys)).compLpL 2 volume
      (cutColumn χ (topZeroSlices (m1LetterCut ξ ω g)))) (fun _ => C) := by
  let f := fun z => L (g z)
  have eq : (fun z => L (m1LetterCut ξ ω g z)) = m1LetterCut ξ ω f := by
    funext z
    simp only [m1LetterCut,f,map_smul]
  have mf : MemLp (m1LetterCut ξ ω f) 2 volume := by
    rw [← eq]
    exact L.comp_memLp' mg
  have hit : (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 r)] (fun z => K (u z)) := by
    filter_upwards [base] with z e
    exact (show I (L (g z)) = K (I (g z)) from DFunLike.congr_fun act (g z)).trans
      ((congrArg K e).trans (pass (u z)))
  rw [cutColumn_compLp, SliceTransport.map_slices L mg, eq]
  exact m1_window_letter_paid I inj K χ ξ ω flat sub mf mu hit paid

end ThermalCrystals.Ground.LiftRegularity
end

/-! # Retain the signed singleton test while projecting both remainders -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private letter_separate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetter

variable {d : ℕ} {Q E H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3
local notation "Z" => Space N × Phys
local notation "IdH" => ContinuousLinearMap.id ℝ H

set_option maxHeartbeats 400000 in
/-- Separate the measured y derivative of the source before applying
the inner mask. The sign of the positive-order form term is negative. -/
theorem m2_receiver_letter_entry (hn : 2 < N) (κ ζ C : ℝ)
    (χ ξ : Cutoff N) (ω η : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1) (k : Fin 3)
    {X : List (Fin N) → List (Fin 3) → Z → H} {D : ℝ}
    (jet : IsMixedSobolevJet (d+3) 2 X) (cap : mixedJetNormSq X (d+3) 2 ≤ D^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure Z), X [] [] z = t (‖z.1‖,z.2))
    (W : Fin 3 → Column N (energyGraph 3 IdH)) (DX : Fin N → Column N (Column 3 H))
    (read : ∀ t, (energyValue (n := 3) IdH).compLpL 2 volume (W t) = m1_box ξ η (X [] [t]))
    (weak : HasHilbertWeakGradientN ((energyValue (n := 3) IdH).compLpL 2 volume (W k)) (fun i => DX i))
    (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I) (J : E →L[ℝ] Column 3 H)
    (inj : Function.Injective J) (A : E →L[ℝ] E)
    (P F : Column 3 H →L[ℝ] Column 3 H) (cmp : J.comp A = P.comp J)
    (sym : P.toLinearMap.IsSymmetric) {Ω : Set (Space N)} (op : IsOpen Ω)
    (sub : tsupport (⇑χ) ⊆ Ω) (w : energyGraph N J)
    (Bₖ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (u₀ : Column N (Column 3 Q))
    (u y : Z → H)
    (rf : F.compLpL 2 volume (energyValue J w) = m1_box ξ ω u)
    (val : P.compLpL 2 volume (energyValue J w) =
      (tagCutMap ω).compLpL 2 volume ((energyValue (n := 3) IdH).compLpL 2 volume (W k)))
    (law : M1LetterProduct I R J A Ω w (m1LetterOrdinary hn κ ζ C ω k y W DX) Bₖ u₀)
    (K : Column 3 H →L[ℝ] Column 3 H) (nk : ‖K‖ ≤ 1) (A₂ : E →L[ℝ] E)
    (L : Column 3 Q →L[ℝ] Column 3 Q) {c b : ℝ} :
    let B := m1FormFlux ((energyTransverse I).comp R.toContinuousLinearMap) Bₖ
    ‖B‖ ≤ c →
    A₂.adjoint.compLpL 2 volume (B.compLpL 2 volume (cutColumn χ u₀)) =
      B.compLpL 2 volume (L.compLpL 2 volume (cutColumn χ u₀)) →
    TopZeroHasRows (d+3) (L.compLpL 2 volume (cutColumn χ u₀)) (fun _ => b) →
    M2ReceiverEntry (d+2) J A P cmp F χ ω u y K A₂
      (m2ReceiverLetterCost κ ζ C χ ξ ω η k D) (fun _ => c * b) := by
  intro B hb move hu
  let S := B.compLpL 2 volume (cutColumn χ u₀)
  have flux : cutColumn χ (-(B.compLpL 2 volume u₀)) = -S := by
    unfold S
    rw [cutColumn_compLp]
    exact (tagCutMap χ).map_neg _
  refine ⟨cutEnergy J χ w,m1AdjointRhs hn κ ζ C χ ω k (fun _ => 0) W DX,-S,?_,
    m1_receiver_box_read J F χ ξ flat ω w _ rf,?_,?_⟩
  · have h := m1_letter_tensor I R J A Ω w _ Bₖ u₀ law
    rw [letter_separate] at h
    rw [← flux,← m1_letter_rhs hn κ ζ C χ ω k (fun _ => 0) W DX J P w weak val]
    exact m1_receiver_box_equation J inj A P cmp sym op χ sub ω w y _ _ h
  · simpa only [one_mul] using topZero_rows_fiber K nk
      (m2_receiver_letter_cost hn κ ζ C χ ξ ω η flat k jet cap rad W DX read weak)
  · unfold S
    rw [map_neg,move]
    simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using
      topZero_rows_smul (-1) (topZero_rows_fiber B hb hu)

end ThermalCrystals.Ground.LiftRegularity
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

open private m1_lift_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate

set_option maxHeartbeats 600000 in
/-- The negative first form derivative is priced on the paid J₀
empty row. Both kinetic reads use the same bare jet. The ordered
field is still the fine unweighted primitive supplied by 2B. -/
theorem m2_receiver_physical_letter (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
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
    {rG sG M₁ : ℝ} (lg : L ≤ rG) (ls : L ≤ sG)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (ha : 0 < a) (hD : 1 ≤ D)
    (Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (χ₀ ξ : Cutoff (2*d+3)) (ω η : Cutoff 3)
    (sx : tsupport (⇑ξ) ⊆ ball 0 L) (sy : tsupport (⇑η) ⊆ ball 0 L)
    {Ω : Set Phys} (ho : IsOpen Ω) (sub : tsupport (⇑ω) ⊆ Ω) (flat : ∀ y ∈ Ω, η y = 1)
    (Oₓ : Set (PartialWaveSpace d)) (px : ∀ x ∈ Oₓ, ξ x = 1)
    (xo : IsOpen Oₓ) (xs : tsupport (⇑χ₀) ⊆ Oₓ)
    {rW A : ℝ} (lw : L ≤ rW)
    {U : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K}
    {price : ℝ}
    {ε r₂ s₂ oB Csh CB b r : ℝ} (hCB : 0 ≤ CB) (he : ε < 1/2)
    (hb : 0 < b) (lr : L ≤ r) (rb : b ≤ r₂) (sb : b ≤ s₂)
    (fit : ‖toCoordCLM S‖ * b < 1/2) (lb : L ≤ b/2)
    (k : Fin 3) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2)).restrictScalars ℝ
    let H := P.compLpL 2 (volume : Measure Phys)
    let K₀ := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
    let W := fun t => ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t)).restrictScalars ℝ
    let K₂ := (E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ
    let J₀ := K₂.compLpL 2 (volume : Measure Phys)
    let g₁ := m2ReceiverLetterCost (twoHoleKappa Z d) ζ C χ₀ ξ ω η k A
    let s₁ := fun _ : List (Fin (2*d+3)) => Real.sqrt D * B 1 * price
    TwoHoleTailCell M c R Z ζ 0 1 1 ε δ r₂ s₂ oB μ ρ Csh CB l hl E hN →
    TopZeroChartJet (d := d) (d+1) M₁ rG sG (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one
        (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z))) U₁ →
    TopZeroChartJet (d := d) (d+1) M₁ rG sG (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one
        (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z))) Y →
    TopZeroChartJet (d := d) (d+3) A rW rW (fun z =>
      E.twoHolePhysicalSmoothMask c R δ (mode z)) U →
    ∀ w₀ : energyGraph (2*d+3) J,
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 r →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r → energyValue J w₀ x y = fine (x,y)) →
    ∀ (gate : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp gate = H.comp J),
    ∀ N : T.Carrier →L[ℝ] T.Carrier, J.comp N = J₀.comp J →
    M1TowerTerminal I (d+3) price (J₀.compLpL 2 volume (m1_box χ₀ ω (U [] []))) →
    M2ReceiverEntry (d+2) J gate H cmp ((W .one).compLpL 2 volume)
      χ₀ ω (U [] [k]) (Y [] [k]) J₀ N g₁ s₁ := by
  intro Z ζ mode fine O I T J P H K₀ W K₂ J₀ g₁ s₁
    tail one two bare w₀ read₀ gate cmp N cmpN paid
  have sx' := sx.trans (ball_subset_ball lb)
  have sy' := sy.trans (ball_subset_ball lb)
  have sw : tsupport (⇑ω) ⊆ tsupport (⇑η) := fun y hy =>
    subset_tsupport (⇑η) (show η y ≠ 0 by rw [flat y (sub hy)]; exact one_ne_zero)
  have supp : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ O := by
    intro z e
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp (sx e.1)) (mem_ball_zero_iff.mp (sy e.2))
  have small : tsupport (⇑ξ) ×ˢ tsupport (⇑ω) ⊆ O := fun _ h => supp ⟨h.1,sw h.2⟩
  have inside := (sw.trans sy).trans (ball_subset_ball la)
  have plateau : ∀ x ∈ tsupport (⇑χ₀), ξ x = 1 := fun x hx => px x (xs hx)
  refine (E.firstLift_ordered_mode_form tail hCB he hb rb sb fit d i
    4 (by decide) 0 0 le_rfl (by norm_num) le_rfl zero_le_one).elim fun V hV => ?_
  have raw : V [] =ᵐ[volume.restrict (ball 0 b)] (fun z => E.twoHoleDepthSmoothMask c R δ 4
      (E.twoHoleWeightW1Mul μ c R Z ζ (oB+ρ) .one (mode z))) := hV.1
  have ordered := hV.2.1
  have forms := hV.2.2
  have start : V [] =ᵐ[volume.restrict O] fine := by
    have le : O ⊆ ball 0 b := ball_subset_ball (lb.trans (half_le_self hb.le))
    have r := ae_mono (Measure.restrict_mono_set volume le) raw
    simp only [twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^4 = δ/2 by ring,
      E.twoHoleWeightW1Mul_one μ c R Z ζ (oB+ρ),ContinuousLinearMap.id_apply] at r
    exact r
  let X := fun e v z => K₀ (U e v z)
  have field := bare.1.of_le (show d+2 ≤ d+3 by omega) (le_refl 2)
  have tight : IsMixedSobolevJet (d+3) 2 X := bare.1.map_clm K₀
  have left : (fun z => W .one (V [] z)) =ᵐ[volume.restrict O] U [] [] := by
    have same : W .one = (E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ :=
      (congrArg (fun T : K →L[ℂ] K => ((E.twoHolePhysicalSmoothMask c R δ).comp T).restrictScalars ℝ)
        (E.twoHoleWeightW1Mul_one μ c R Z ζ (o+ρ))).trans
        (congrArg (fun T : K →L[ℂ] K => T.restrictScalars ℝ) (ContinuousLinearMap.comp_id _))
    filter_upwards [start,topZero_chart_jet_ball bare lw lw] with z a e
    exact (congrArg (fun T : K →L[ℝ] K => T (V [] z)) same).trans
      ((congrArg (E.twoHolePhysicalSmoothMask c R δ) a).trans
      ((E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
        (show 2*(δ/2) ≤ δ by linarith) (mode z)).trans e.symm))
  let h := E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2
  refine (m1_lift_weight Q (E.twoHoleGateFirst μ hμ c R Z ζ (o+ρ) 0 0 δ 2)
    (E.twoHoleGateRep_perm μ hμ c R Z ζ (o+ρ) 0 0 δ 2)).elim fun Lq act => ?_
  have sym₀ : P.toLinearMap.IsSymmetric := fun x y =>
    congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S h)) x y)
  have sym : H.toLinearMap.IsSymmetric := fun x y => symmetric_column_pair (n := 3) P sym₀ x y
  let Bv := fun t z => P (V t z)
  have base : Bv [] =ᵐ[volume.restrict O] X [] [] := by
    have project := (E.m1_gate_actions μ hμ c R Z ζ (o+ρ) hδ .one).1
    filter_upwards [left] with z e
    exact (project _).trans (congrArg K₀ e)
  have obs : Bv [] =ᵐ[volume.restrict O] (fun z => K₀
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one (mode z))) := by
    filter_upwards [base,topZero_chart_jet_ball bare lw lw] with z a e
    exact a.trans ((congrArg K₀ e).trans
      ((E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl (mode z)).trans
        (congrArg (fun T : K →L[ℂ] K => K₀ (T (mode z)))
          (E.twoHoleWeightW1Mul_one μ c R Z ζ (o+ρ))).symm))
  have graph := ordered.m1_window_letter_graph I (physicalEvaluation_injective Q) T.toGraph
    (forms green C Q) hb lb k ξ η ω sx' sy' sw supp P (W .one) (W .one) Lq act
    field field (tight.of_le (by omega : d+1 ≤ d+3) le_rfl) left left base
  have order := graph.1
  refine graph.2.elim fun W₁ h₁ => h₁.elim fun DX h₂ => ?_
  have seen := h₂.1
  have rep := h₂.2.1
  have weak := h₂.2.2.1
  refine h₂.2.2.2.elim fun f h₃ => h₃.elim fun df h₄ => ?_
  have mf := h₄.1
  have ef := h₄.2.1
  have eg := h₄.2.2.1
  have mu := h₄.2.2.2.1
  have md := h₄.2.2.2.2.1
  have mg := h₄.2.2.2.2.2.1
  have me := h₄.2.2.2.2.2.2.1
  have dy := h₄.2.2.2.2.2.2.2.1
  refine h₄.2.2.2.2.2.2.2.2.elim fun w h₅ => ?_
  have ev := h₅.1
  have rf := h₅.2.1
  let g := fun z => Lq (f z)
  have gateAct (z : Q.Carrier) : Q.evaluation (Lq z) = twoHoleColumnMult S h (Q.evaluation z) :=
    DFunLike.congr_fun act z
  have product := E.m1_uniform_letter_product (wt := .one) (M₁ := M₁) (r₁ := b) (s₁ := b/2) hN
    green c R hδ hL
    inj sep Q cut hc hr cont inc sel F ha hD la d i μ hμ o lr lg ls U₁ Y k ξ η ω sx' sy' supp
    px ho sub flat inside Bv order W₁ DX one f mf (ef.trans start) w₀ read₀ two obs rep weak
    Lq gateAct df g eg mu md mg me dy w ev
  have val := product.1
  have law := product.2
  refine (F.m2_receiver_form ha hD N cmpN).elim fun A₂ hA => ?_
  have act₂ := hA.1
  have move := hA.2
  have pass : ∀ v, K₂ (K₀ v) = K₂ v :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R (by positivity : 0 < 2*δ)
      (show 2*(2*δ) ≤ 8*δ by linarith)
  have rows := m2_receiver_letter_paid I (physicalEvaluation_injective Q) K₀ K₂ A₂ act₂ pass
    χ₀ ξ ω plateau small mg (field.memLp [] [] (by simp) (by simp)) (eg.trans base) paid
  have pos : 0 ≤ B 1 := by
    have unit : ‖yAxis 0‖ = 1 := by simp [yAxis,EuclideanSpace.single,PiLp.norm_single]
    have t := F.bound 1 (fun _ => yAxis 0) 0
    simpa only [unit,Finset.prod_const_one,mul_one] using (norm_nonneg _).trans t
  have bounds := PhysicalSecondTagFields.m1_letter_flux_bounds Q F ha hD pos k
  have hj := bounds.2.1
  have flux := bounds.2.2.2.2
  have nk : ‖K₀‖ ≤ 1 := by
    unfold K₀
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  have cap : mixedJetNormSq X (d+3) 2 ≤ A^2 :=
    (mixedJetNormSq_map_clm_le bare.1 K₀).trans
      ((mul_le_of_le_one_left (mixedJetNormSq_nonneg _ _ _)
        (pow_le_one₀ (norm_nonneg _) nk)).trans bare.2.1)
  have rad : ∃ t : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (Chart d)),
      X [] [] z = t (‖z.1‖,z.2) := by
    obtain ⟨t,e⟩ := bare.2.2.1
    exact ⟨fun z => K₀ (t z),e.mono fun z h => congrArg K₀ h⟩
  have nj : ‖J₀‖ ≤ 1 := by
    refine K₂.norm_compLpL_le.trans ?_
    unfold K₂
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  let dir : Fin 1 → Phys := Fin.cons (yAxis k) Fin.elim0
  let u := topZeroSlices (m1LetterCut ξ ω g)
  exact m2_receiver_letter_entry (d := d) (D := A) (b := price) (c := Real.sqrt D * B 1)
    (by omega : 2 < 2*d+3) (twoHoleKappa Z d) ζ C χ₀ ξ ω η plateau k tight cap rad W₁ DX seen weak
    I T.toGraph J hj gate H ((W .one).compLpL 2 volume) cmp sym xo xs w (F.lp 1 dir) u
    (U [] [k]) (Y [] [k]) rf val (law gate cmp sym) J₀ nj N (A₂.compLpL 2 volume)
    flux (move (2*d+3) 1 one_pos dir (cutColumn χ₀ u)) rows

end ThermalCrystals.Ground.GroundCell
