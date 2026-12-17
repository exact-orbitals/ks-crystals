import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstEdges
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstApply
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.LiftReceiverProbe

/-! # Paired graph and both lower Q edges at the physical sharp radius -/

/-! # Identify the paired graph from the ordered unit columns on a common window -/

/-! # Match the physical first-lift column before taking X derivatives -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff

universe u
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Two ordered tests transfer the derivative to the same padded
test function. The intermediate letter is used only under the integral. -/
theorem M1ModeLetter.pair_test (χ : Cutoff n) (η : Cutoff 3)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑χ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (U : List (Fin 3) → Space n × Phys → H) (j k : Fin 3)
    (first : M1ModeLetter X Y U [] k) (second : M1ModeLetter X Y U [k] j)
    {g : Space n × Phys → H} (mg : MemLp g 2 volume)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → g (x,y) = U [] (x,y))
    (T : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(T x) =ᵐ[volume] fun y => η y • χ x • U [j,k] (x,y))
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (b : MemLp φ 2 volume)
    (d : MemLp (yTestDerivative k (yTestDerivative j (φ * ⇑η))) 2 volume) :
    cutColumn χ (probe d (topZeroOuter g)) =
      (probe (H := H) b).compLpL 2 volume T := by
  unfold M1ModeLetter at first second
  let ψ := φ * ⇑η
  let D := yTestDerivative k (yTestDerivative j ψ)
  have sψ : ContDiff ℝ ∞ ψ := hs.mul η.contDiff
  have cψ : HasCompactSupport ψ := hc.mul_right
  have tψ : tsupport ψ ⊆ tsupport (⇑η) := tsupport_mul_subset_right
  have sj : ContDiff ℝ ∞ (yTestDerivative j ψ) := yTestDerivative_smooth j sψ
  have cj : HasCompactSupport (yTestDerivative j ψ) := cψ.fderiv_apply ℝ _
  have tj : tsupport (yTestDerivative j ψ) ⊆ tsupport (⇑η) :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tψ
  have sd : ContDiff ℝ ∞ D := yTestDerivative_smooth k sj
  have cd : HasCompactSupport D := cj.fderiv_apply ℝ _
  have td : tsupport D ⊆ tsupport (⇑η) :=
    (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans tj
  let G := topZeroSlices g
  let Pd : Column 3 H →L[ℝ] H := probe d
  let Pb : Column 3 H →L[ℝ] H := probe b
  have eq : probe d (topZeroOuter g) = Pd.compLpL 2 volume G :=
    topZero_outer_probe mg sd.continuous cd
  rw [eq]
  apply Lp.ext
  filter_upwards [cutColumn_ae χ (Pd.compLpL 2 volume G), Pd.coeFn_compLpL G,
    Pb.coeFn_compLpL T, topZeroSlices_ae mg, base, rep, (ae_restrict_iff' hx).mp first,
    (ae_restrict_iff' hx).mp second] with x cut val hit old start finish h₁ h₂
  refine cut.trans ?_
  rw [val, hit]
  change χ x • probe d (G x) = probe b (T x)
  rw [ColumnTransport.probe_weighted b η (χ x) (fun y => U [j,k] (x,y)) (T x) finish]
  by_cases ax : x ∈ tsupport (⇑χ)
  · have left : probe d (G x) = ∫ y, D y • U [] (x,y) := by
      refine ColumnTransport.probe_local d _ (fun y => U [] (x,y)) ?_
      filter_upwards [old,start] with y e h hy
      change topZeroSlices g x y = g (x,y) at e
      exact e.trans (h ax (td hy))
    have one := h₁ (sx ax) _ sj cj (tj.trans sy)
    have two := h₂ (sx ax) ψ sψ cψ (tψ.trans sy)
    change (∫ y, D y • U [] (x,y)) = -∫ y, yTestDerivative j ψ y • U [k] (x,y) at one
    rw [left,one,two,neg_neg]
  · rw [image_eq_zero_of_notMem_tsupport ax,zero_smul,zero_smul]

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The once-gated value of the paired graph is the ordered [j,k] column.
Only the common support needs the empty-word identification. The two
derivatives land on the same product test in the order k after j. -/
theorem m1_window_ordered_pair (V : F →L[ℝ] Column n H) (J : H →L[ℝ] H)
    (χ : Cutoff n) (η : Cutoff 3) (w dw : energyGraph 3 V)
    (j k : Fin 3) (read : energyValue V dw = energyGradient V k w)
    {f g : Space n × Phys → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (root : topZeroOuter f = energyValue V w)
    (seed : cutColumn η ((J.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
      ((tagCutMap χ).compLpL 2 volume (energyGradient V j dw))) = topZeroOuter g)
    {b L : ℝ} (sx : tsupport (⇑χ) ⊆ ball (0 : Space n) L)
    (sy : tsupport (⇑η) ⊆ ball (0 : Phys) L) (small : L ≤ b/2) (hb : 0 < b)
    (U : List (Fin 3) → Space n × Phys → H)
    (first : M1ModeLetter (ball 0 (b/2)) (ball 0 b) U [] k)
    (second : M1ModeLetter (ball 0 (b/2)) (ball 0 b) U [k] j)
    (base : (fun z => J (f z)) =ᵐ[volume.restrict (ball 0 L)] U [])
    (mjk : MemLp (m1LetterCut χ η (U [j,k])) 2 volume) :
    topZeroSlices g = topZeroSlices (m1LetterCut χ η (U [j,k])) := by
  have h : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → J (f (x,y)) = U [] (x,y) := by
    rw [EventuallyEq,ae_restrict_iff' measurableSet_ball,Measure.volume_eq_prod] at base
    filter_upwards [Measure.ae_ae_of_ae_prod base] with x ex
    filter_upwards [ex] with y ey ax ay
    apply ey
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp (sx ax)) (mem_ball_zero_iff.mp (sy ay))
  apply ColumnTransport.ext_of_inner_probes
  intro φ hs hc p
  have cψ : HasCompactSupport (φ * ⇑η) := hc.mul_right
  have d : MemLp (yTestDerivative k (yTestDerivative j (φ * ⇑η))) 2 volume :=
    (yTestDerivative_smooth k (yTestDerivative_smooth j (hs.mul η.contDiff))).continuous.memLp_of_hasCompactSupport
      ((cψ.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k))
  have eq : probe p (topZeroOuter g) = (probe (H := H) p).compLpL 2 volume (topZeroSlices g) :=
    topZero_outer_probe mg hs.continuous hc
  have left : probe p (topZeroOuter g) =
      cutColumn χ (probe d (topZeroOuter (fun z => J (f z)))) :=
    m1_mode_graph_probe V J (ContinuousLinearMap.id ℝ H) χ η w dw j k read mg mf
      root.symm seed hs hc p d
  rw [← eq,left]
  have rep : ∀ᵐ x ∂(volume : Measure (Space n)),
      ⇑(topZeroSlices (m1LetterCut χ η (U [j,k])) x) =ᵐ[volume]
        fun y => η y • χ x • U [j,k] (x,y) := topZeroSlices_ae mjk
  have sb : tsupport (⇑η) ⊆ ball (0 : Phys) b := sy.trans (ball_subset_ball (by linarith))
  exact M1ModeLetter.pair_test χ η measurableSet_ball (sx.trans (ball_subset_ball small))
    sb U j k first second (J.comp_memLp' mf) h (topZeroSlices (m1LetterCut χ η (U [j,k])))
    rep hs hc p d

end ThermalCrystals.Ground.LiftRegularity
end

/-! # Common choice of the projected form and value at depth three -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity AxisBootstrap
attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance] GraphTransport.graphInner

variable {H Q E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} {b ε κ A : ℝ} {U : List (Fin 3) → Chart d → H}
local notation "N" => ((2:ℕ)*d+(3:ℕ))

open private firstLift_seed_cut_mem from ThermalCrystals.Ground.FirstLiftSeedColumn

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity TopZero
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
attribute [local instance] GraphTransport.graphInner
open private firstLift_seed_cut_mem from ThermalCrystals.Ground.FirstLiftSeedColumn

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- Use depth four to obtain the physical graph and depth three of the
same sharp tail to identify it. The real form, the green representative
and all three test cutoffs persist through the identification. -/
theorem m1_window_paired_of_tail (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = n+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C Bd Bs : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (inj : L ≤ greenInjectivityRadius S) (sep : cellPoint S R - cellPoint S c ≠ 0)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (cut : FieldTagCutoffs S) (hc : EqOn cut.χ 1 (closedBall c L))
    (hr : EqOn cut.η 1 (closedBall R L))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (ball 0 L))
    (inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet n (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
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
    let κ := twoHoleKappa Z d
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let I := Q.evaluation.restrictScalars ℝ
    let P := (E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ
    let V := energyValue («n» := (2:ℕ)*d+(3:ℕ)) I
    let J := P.compLpL 2 (volume : Measure (PartialWaveSpace d))
    let Y := tagCutMap (H := K) χ
    let T := F.varyingDomain ha hD
    let H := (energyValue I).comp T.toGraph.toContinuousLinearMap
    TwoHoleTailCell M c R Z ζ 0 1 1 ε δ r₂ s₂ oB μ ρ Csh CB l hl E hN →
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ oG .one (src z))) U₁ →
    ∀ v₀ : energyGraph (2*d+3) H,
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 b₀ →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b₀ → energyValue H v₀ x y = fine (x,y)) →

    ∃ (w : energyGraph (3:ℕ) V) (dw : Fin 3 → energyGraph (3:ℕ) V)
      (v : energyGraph (2*d+3) H) (f g : Chart d → K),
      MemLp f 2 volume ∧ topZeroOuter f = energyValue V w ∧ f =ᵐ[volume.restrict O] fine ∧
      (∀ t, energyValue V (dw t) = energyGradient V t w) ∧
      MemLp g 2 volume ∧ energyValue H v = topZeroSlices g ∧
      cutColumn η (J.compLpL 2 volume (Y.compLpL 2 volume (energyGradient V j (dw k)))) =
        topZeroOuter g ∧
      ∃ (U : List (Fin 3) → Chart d → K) (q : List (Fin 3) → Chart d → Q.Carrier),
        FirstLiftOrdered d b b ε κ CB U ∧
        (∀ t : List (Fin 3), t.length ≤ 2 →
          MemLp (q t) 2 (volume.restrict (ball 0 (b/2))) ∧
          (fun z => I (q t z)) =ᵐ[volume.restrict (ball 0 (b/2))] U t) ∧
        (fun z => I (q [] z)) =ᵐ[volume.restrict O] (fun z => P (fine z)) ∧
        energyValue H v = topZeroSlices (m1LetterCut χ η (U [j,k])) ∧
        M1WindowFormRead I T.toGraph χ ξ η Ω j k q v := by
  intro Z ζ κ mode fine O src I P V J Y T H tail wide v₀ root
  refine (E.m1_window_graph_of_tail hN green c R hδ hL inj sep Q cut hc hr cont inc sel F la
      d i μ oG lr ls U₁ ha hD χ ξ η sx sy ho sub flat j k hCB he hb bb rb sb fit small
      α β ax ay px py tail wide v₀ root).elim fun w hw => hw.elim fun dw hdw =>
    hdw.elim fun v hv => hv.elim fun f hf => hf.elim fun g hg => ?_
  have mf := hg.1
  have val := hg.2.1
  have same := hg.2.2.1
  have grad := hg.2.2.2.1
  have mg := hg.2.2.2.2.1
  have ex := hg.2.2.2.2.2.1
  have ey := hg.2.2.2.2.2.2
  refine (E.firstLift_ordered_mode_form tail hCB he hb rb sb fit d i
    3 (by decide) 0 0 le_rfl (by norm_num) le_rfl zero_le_one).elim fun U hU => ?_
  have raw := hU.1
  have ordered := hU.2.1
  have forms := hU.2.2
  have mass : U [] =ᵐ[volume.restrict (ball 0 b)] (fun z => E.twoHoleDepthSmoothMask c R δ 3
      (E.twoHoleWeightW1Mul μ c R Z ζ (oB+ρ) .one (mode z))) := raw
  have start : U [] =ᵐ[volume.restrict (ball 0 b)] (fun z => P (mode z)) := by
    have h : U [] =ᵐ[volume.restrict (ball 0 b)]
        (fun z => E.twoHolePhysicalSmoothMask c R δ (mode z)) := by
      simpa only [twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^3 = δ by ring,
        E.twoHoleWeightW1Mul_one,ContinuousLinearMap.id_apply] using mass
    exact h
  have hit : U [] =ᵐ[volume.restrict O] (fun z => P (fine z)) := by
    have localize : U [] =ᵐ[volume.restrict O] (fun z => P (mode z)) :=
      ae_mono (Measure.restrict_mono_set volume (ball_subset_ball (by linarith only [small, hb] : L ≤ b))) start
    have comp : ∀ u, P (E.twoHolePhysicalSmoothMask c R (δ/2) u) = P u := fun u =>
      E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ) (show 2*(δ/2) ≤ δ by linarith only []) u
    filter_upwards [localize] with z eq
    exact eq.trans (comp (mode z)).symm
  have base : (fun z => P (f z)) =ᵐ[volume.restrict O] U [] := by
    filter_upwards [same,hit] with z e h
    exact (congrArg P e).trans h.symm
  have bl : L ≤ b/2 := by linarith only [small, hb]
  have total (t : List (Fin 3)) : ∃ q : Chart d → Q.Carrier, t.length ≤ 2 →
      MemLp q 2 (volume.restrict (ball 0 (b/2))) ∧
      (fun z => I (q z)) =ᵐ[volume.restrict (ball 0 (b/2))] U t := by
    by_cases h : t.length ≤ 2
    · exact (forms green C Q t h).elim fun q hq => ⟨q, fun _ => hq⟩
    · exact ⟨fun _ => 0, fun ht => (h ht).elim⟩
  choose q mq using total
  have inside : tsupport (⇑η) ⊆ ball (0 : Phys) L := by
    intro y hy
    apply sy
    refine Classical.byContradiction fun no => ?_
    exact one_ne_zero ((flat y (sub hy)).symm.trans (image_eq_zero_of_notMem_tsupport no))
  have ax := sx.trans (ball_subset_ball bl)
  have ay := inside.trans (ball_subset_ball bl)
  have mt : MemLp (U [j,k]) 2 (volume.restrict (ball 0 (b/2))) :=
    MemLp.ae_eq (mq [j,k] (by simp)).2 (I.comp_memLp' (mq [j,k] (by simp)).1)
  have mjk : MemLp (m1LetterCut χ η (U [j,k])) 2 volume :=
    firstLift_seed_cut_mem χ η ax ay mt
  have paired : energyValue H v = topZeroSlices (m1LetterCut χ η (U [j,k])) :=
    ex.trans (m1_window_ordered_pair V P χ η w (dw k) j k (grad k) mf mg val ey sx inside bl hb U
      (ordered [] (by simp) k).1 (ordered [k] (by simp) j).1 base mjk)
  have project : M1WindowFormRead I T.toGraph χ ξ η Ω j k q v := ordered.m1_window_project I (physicalEvaluation_injective Q) T.toGraph χ ξ η
    ax (sy.trans (ball_subset_ball bl)) ay ho sub flat j k q mq mjk v paired
  have q₀ : (fun z => I (q [] z)) =ᵐ[volume.restrict O] U [] :=
    ae_mono (Measure.restrict_mono_set volume (ball_subset_ball bl)) (mq [] (by simp)).2
  exact ⟨w,dw,v,f,g,mf,val,same,grad,mg,ex,ey,U,q,ordered,mq,q₀.trans hit,paired,project⟩

end ThermalCrystals.Ground.GroundCell
