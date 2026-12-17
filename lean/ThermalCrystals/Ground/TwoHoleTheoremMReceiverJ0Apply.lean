import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Entry
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Joint

/-! # The unweighted rectangle from two signed remainder estimates -/

/-! # The unweighted rectangle with the first lift as the only input jet -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity ShellRates
open private window_sub from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle

attribute [local instance] InnerProductSpace.complexToReal
variable {d p : ℕ} {L C : ℝ}
    {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "N" => 2*d+3
local notation "Z" => PartialWaveSpace d × Phys
local notation "Sheet" H:max => List (Fin N) → List (Fin 3) → Z → H

/-- The final order p+1 in X is recovered from the signed energy
successor. The input needs only order p and the two y edges.
The window and its price are the original rectangle choices. -/
theorem m2_receiver_rectangle (ev : Q →L[ℂ] K) (inj : Function.Injective ev)
    (hL : 0 < L) {f : Z → K} {U : Sheet K}
    (kin : IsMixedSobolevJet p 2 U)
    (profile : ∃ t : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure Z), U [] [] z = t (‖z.1‖, z.2))
    (base : ∀ᵐ z ∂(volume : Measure Z), z.1 ∈ ball 0 L → z.2 ∈ ball 0 L → U [] [] z = f z)
    (paid : ∀ v : List (Fin 3), v.length ≤ 2 → ∃ u : Column N (Column 3 K),
      M1TowerTerminal (ev.restrictScalars ℝ) p C u ∧
        ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
          x ∈ ball 0 L → y ∈ ball 0 L → u x y = U [] v (x,y)) :
    TheoremMRectangle d p ev (L/2) (L/2) (radiusBudget N p hL C) f := by
  let I := ev.restrictScalars ℝ
  let O := ball (0 : Z) L
  let χ := window N hL
  have sub : tsupport (⇑χ) ⊆ O := window_sub hL
  choose! u rows hit₀ using paid
  choose! A B D root cost grad read using fun v hv =>
    m2_receiver_read I (kin.memLp [] v (by simp) hv) (rows v hv) (hit₀ v hv)
  let X : Sheet K := fun w v => A v w
  let V : Sheet Q := fun w v => B v w
  obtain ⟨xjet,xcost,yjet,ycost,qjet,qcost,qhit,hit⟩ :=
    m2_receiver_joint (C := C) I inj measurableSet_ball χ sub kin X V (fun w v => D v w)
      root (fun w v hw hv => cost v hv w hw) (fun w v hw hv => grad v hv w hw)
      (fun w v hw hv => read v hv w hw)
  have cap : max (budget C χ (p+1) 2) (max (budget C χ p 3) (budget C χ p 2)) ≤
      radiusBudget N p hL C ^ 2 := by
    dsimp only [radiusBudget]
    rw [Real.sq_sqrt']
    exact le_max_left _ _
  have bx := (max_le_iff.mp cap).1
  obtain ⟨by',bq⟩ := max_le_iff.mp (max_le_iff.mp cap).2
  refine ⟨joint C χ (X [] []),joint C χ (V [] []),⟨xjet,xcost.trans bx,?_,?_⟩,
    yjet,ycost.trans by',qjet,qcost.trans bq,qhit⟩
  · obtain ⟨t,rad⟩ := profile
    have a : 0 < L/2 := by linarith
    have b : L/2 < 3*L/4 := by linarith
    refine ⟨fun z => (radialBump a b (z.1^2) * radialCutoff a b z.2) • t z,?_⟩
    filter_upwards [hit,rad] with z hz e
    exact hz.trans (congrArg (fun v => χ z • v) e)
  · filter_upwards [hit,base] with z hz e x y
    have a : 0 < L/2 := by linarith
    have b : L/2 < 3*L/4 := by linarith
    have one : χ z = 1 := by
      change radialCutoff a b z.1 * radialCutoff a b z.2 = 1
      rw [radialCutoff_eq_one a b (mem_ball_zero_iff.mp x).le,
        radialCutoff_eq_one a b (mem_ball_zero_iff.mp y).le,one_mul]
    have le : L/2 ≤ L := by linarith
    rw [hz,one,one_smul]
    exact e (ball_subset_ball le x) (ball_subset_ball le y)

end ThermalCrystals.Ground.M1Tight
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic LiftRegularity
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "H" => ColumnSpace' S n

open M1Tight
open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

set_option maxHeartbeats 400000 in
/-- Keep the original unit W₁ equation and its first read. Price the
ordinary remainder after K and the dual remainder after the adjoint
of the form action. Both prices must be for those same witnesses.
No d+4 input jet or third receiver row occurs on the right. -/
theorem PhysicalSecondTagFields.m2_receiver_apply
    (hn : 2 ≤ M.q*l^3) {hn' : M.q*l^3 = n+2} (green : GreenLocalRepresentative S E.cell.green)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ o : ℝ)
    {δ C a D : ℝ} {B : ℕ → ℝ} (hδ : 0 < δ)
    {Q : E.NormingExteriorForm hn' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    (d : ℕ) (i : Fin (2*d+1)) (χ : Cutoff (2*d+3)) (ω : Cutoff 3)
    {b r s r' s' L A G₁ G₂ : ℝ} (lb : L ≤ b) (lr : L ≤ r) (ls : L ≤ s)
    (lr' : L ≤ r') (ls' : L ≤ s')
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑ω) ⊆ ball (0 : Chart d) L)
    {X Y Z₀ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → H}
    {t : ℝ} (ht : 0 < t) (tl : t ≤ L)
    (px : ∀ x ∈ ball (0 : PartialWaveSpace d) t, χ x = 1)
    (py : ∀ y ∈ ball (0 : Phys) t, ω y = 1) :
    let f := E.twoHoleLiftedMode hn c R Z ζ d i
    let src := E.twoHoleLiftedSource hn green c R Z ζ (δ/2) d i
    let W := E.twoHoleWeightW1Mul μ c R Z ζ o .one
    let Jδ := E.twoHolePhysicalSmoothMask c R δ
    let Lδ := Jδ.restrictScalars ℝ
    let wide := ((Jδ.comp W).restrictScalars ℝ).compLpL 2 (volume : Measure Phys)
    let P := ((twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o 0 0 δ 2)).restrictScalars ℝ).compLpL
      2 (volume : Measure Phys)
    let K := ((E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ).compLpL
      2 (volume : Measure Phys)
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    TopZeroChartJet (d := d) (d+3) A b b (fun z => Jδ (f z)) X →
    TopZeroChartJet (d := d) (d+1) G₁ r s (fun z => E.twoHoleDepthSmoothMask c R δ 2 (W (src z))) Y →
    TopZeroChartJet (d := d) (d+2) G₂ r' s' (fun z => E.twoHoleDepthSmoothMask c R δ 0 (src z)) Z₀ →
    ∀ (A₀ : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp A₀ = P.comp J),
    ∃ A₂ : T.Carrier →L[ℝ] T.Carrier, J.comp A₂ = K.comp J ∧
      ∀ (g σ : List (Fin 3) → List (Fin (2*d+3)) → ℝ),
      let ordinary := fun v w => topZeroBoxCost χ ω |G₂| w + g v w
      let u := topZeroBoxCost χ ω |A|
      let loss := fun w => topZeroIMSCost Λ (4*δ) * u w
      let price := m1TowerPrice (d+2) D ordinary σ u loss
      (∀ v : List (Fin 3), v.length ≤ 2 →
        M2ReceiverEntry (d+2) J A₀ P cmp wide χ ω (m1TowerSeedSheet Lδ X [] v) (Y [] v)
          K A₂ (g v) (σ v) →
        M1TowerTerminal I (d+3) price (K.compLpL 2 volume (m1_box χ ω (X [] v)))) ∧
      ((∀ v : List (Fin 3), v.length ≤ 2 →
        M2ReceiverEntry (d+2) J A₀ P cmp wide χ ω (m1TowerSeedSheet Lδ X [] v) (Y [] v)
          K A₂ (g v) (σ v)) →
      TheoremMRectangle d (d+3) Q.evaluation (t/2) (t/2)
        (radiusBudget (2*d+3) (d+3) ht price)
        (fun z => E.twoHolePhysicalSmoothMask c R (8*δ) (f z))) := by
  intro f src W Jδ Lδ wide P K I T J bare one two A₀ cmp
  have measured : M1TowerWide (d := d) b A (fun z => Jδ (W (f z))) X := by
    have unit : W = ContinuousLinearMap.id ℂ H := E.twoHoleWeightW1Mul_one μ c R Z ζ o
    rw [unit]
    exact ⟨bare.1.of_le (by omega) le_rfl,
      (mixedJetNormSq_mono X (show d+2 ≤ d+3 by omega) (le_refl 2)).trans bare.2.1,
      topZero_chart_jet_ball bare le_rfl le_rfl⟩
  have ent :=
    PhysicalSecondTagFields.m2_receiver_entries (Q := Q) (X := X) (U := X) (Y := Y) (Z₀ := Z₀)
      (A := A) (A₁ := A) (G₁ := G₁) (G₂ := G₂) hn green μ hμ c R Z ζ o hδ F ha hD d i χ ω
      lb lr ls lr' ls' sub bare measured one two A₀ cmp
  refine ent.elim fun A₂ ent => ent.elim fun N ent => ent.elim fun act ent => ?_
  have sym := ent.1
  have ims := ent.2.1
  have retest := ent.2.2
  refine ⟨A₂,act,?_⟩
  intro g σ ordinary u loss price
  have lower (v : List (Fin 3)) (hv : v.length ≤ 2)
      (entry : M2ReceiverEntry (d+2) J A₀ P cmp wide χ ω (m1TowerSeedSheet Lδ X [] v) (Y [] v)
        K A₂ (g v) (σ v)) :
      M1TowerTerminal I (d+3) price (K.compLpL 2 volume (m1_box χ ω (X [] v))) := by
    obtain ⟨w,G,S₁,old,read,hg,hs⟩ := entry
    have r := retest v hv w G S₁ old read
    refine (congrArg (M1TowerTerminal I (d+3) price) r.2.2.1).mp ?_
    exact m1_tower_terminal (p := d+2) I (F.lp 0 Fin.elim0) T hD (F.lp_comparison ha)
      A₂ K N act sym ims w _ _ r.1 (ordinary v) (σ v) u loss
      (topZero_rows_add r.2.1 hg) hs r.2.2.2.1 r.2.2.2.2
      (m1_tower_price_bound (d+2) D ordinary σ u loss v hv)
  refine ⟨lower,?_⟩
  intro rows
  let M₀ := (E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ
  let V := fun w v z => M₀ (X w v z)
  have kin : IsMixedSobolevJet (d+3) 2 V := bare.1.map_clm M₀
  refine m2_receiver_rectangle (d := d) (p := d+3) Q.evaluation
    (physicalEvaluation_injective Q) ht kin ?_ ?_ ?_
  · obtain ⟨profile,he⟩ := bare.2.2.1
    exact ⟨fun z => M₀ (profile z),he.mono fun z e => congrArg M₀ e⟩
  · filter_upwards [bare.2.2.2] with z h x y
    have le := tl.trans lb
    exact (congrArg M₀ (h (ball_subset_ball le x) (ball_subset_ball le y))).trans
      (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ (by linarith : 2*δ ≤ 8*δ) (f z))
  intro v hv
  refine ⟨K.compLpL 2 volume (m1_box χ ω (X [] v)),lower v hv (rows v hv),?_⟩
  have box : K.compLpL 2 volume (m1_box χ ω (X [] v)) = m1_box χ ω (V [] v) :=
    m2_receiver_box χ ω isOpen_ball sub M₀ bare.1 kin EventuallyEq.rfl v hv
  rw [box]
  filter_upwards [m1_box_ae χ ω (kin.memLp [] v (by simp) hv)] with x a
  filter_upwards [a] with y e hx hy
  rw [e,px x hx,py y hy]
  exact (congrArg _ (one_smul _ _)).trans (one_smul _ _)

end ThermalCrystals.Ground.GroundCell
