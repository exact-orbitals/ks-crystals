import ThermalCrystals.Ground.FirstLiftOrderedRoot
import ThermalCrystals.Ground.FirstLiftFineSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPhysical
import ThermalCrystals.Ground.FirstLiftFieldEnergy
import ThermalCrystals.Ground.FirstLiftDerivativeCuts
import ThermalCrystals.Ground.FirstLiftFineChart

/-! # The sharp empty graph and its physical squared field test -/

/-! # The once-gated source of the sharp empty row -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GateKinetic ColumnEngine TransverseDomain
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂

open private firstLift_fine_integrable from ThermalCrystals.Ground.FirstLiftOrderedRoot
open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

set_option backward.isDefEq.respectTransparency false in
/-- Read the clipped δ/4 multiplier only after its depth-three field
gate. Apply the 2δ mask to both sides, at the same G1 observation. -/
theorem m1_window_root_source
    (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ C r L rG sG M₁ : ℝ} (hδ : 0 < δ)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (o : ℝ)
    (fit : ‖toCoordCLM S‖ * r < 1/2)
    (small : ∀ x ∈ ball (0 : Phys) r, ‖greenProjection S x‖ ≤ ((δ/2)/2)/(l:ℝ))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (closedBall 0 r))
    (lr : L ≤ r) (lg : L ≤ rG) (ls : L ≤ sG)
    (d : ℕ) (i : Fin (2*d+1))
    (Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (θ : Cutoff (2*d+3)) (flat : ∀ x ∈ ball (0 : PartialWaveSpace d) r, ⇑θ =ᶠ[𝓝 x] fun _ => 1)
    (g : Column 3 (Column 3 K)) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 1 0 δ 2)).restrictScalars ℝ
    let src := cuspSourceColumn (twoHoleKappa Z d) θ (jetColumn (normalizedRealMode d i g))
    (∀ᵐ x ∂volume, x ∈ ball (0 : Phys) r → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) r →
      g x y = -(E.twoHoleBMultiplier hN green c R ((δ/2)/2) x y (E.twoHoleGaugedColumn hN c R ζ (x,y)))) →
    TopZeroChartJet (d := d) (d+1) M₁ rG sG (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .field
        (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z))) Y →
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → P (src x y) = Y [] [] (x,y) := by
  intro Z ζ P src hg jet
  let D₃ := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 1 0 δ 3)).restrictScalars ℝ
  let B := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
  let raw := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
  have gates := E.m1_tower_root_gates μ hμ c R Z ζ (o+ρ) hδ Q
  have h₃ := gates.2.1
  have project := gates.2.2.1
  have act (v : K) : P v = B (D₃ v) :=
    (project v).trans (congrArg B (DFunLike.congr_fun h₃ v).symm)
  have localSrc := E.firstLift_j3_source_mode hN green c R Z ζ μ hμ o hδ small
    (firstLift_fine_integrable E hN green c R ζ (δ/2) fit cont) g hg d i θ flat
  have base : Y [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)] (fun z => P (raw z)) := by
    have h := topZero_chart_jet_ball jet lg ls
    filter_upwards [h] with z hz
    rw [hz,twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^2 = 2*δ by ring]
    exact ((mode_gate E μ hμ c R Z ζ (o+ρ) hδ .field).2 (raw z)).symm
  rw [EventuallyEq,ae_restrict_iff' measurableSet_ball,Measure.volume_eq_prod] at base
  filter_upwards [localSrc,Measure.ae_ae_of_ae_prod base] with x e a
  by_cases hx : x ∈ ball (0 : PartialWaveSpace d) L
  · filter_upwards [e (ball_subset_ball lr hx),a] with y eq b _ hy
    have xy : (x,y) ∈ ball (0 : Chart d) L := by
      rw [mem_ball_zero_iff,Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
    have h : D₃ (src x y) = D₃ (raw (x,y)) := eq (ball_subset_ball lr hy)
    exact (act _).trans ((congrArg B h).trans ((act _).symm.trans (b xy).symm))
  · exact ae_of_all _ fun _ h => (hx h).elim

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GateKinetic ColumnEngine TransverseDomain
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂

/-- Two real inner products with the same norm agree (polarization). -/
private theorem inner_of_norm {F : Type*} [SeminormedAddCommGroup F]
    (a b : InnerProductSpace ℝ F) (x y : F) :
    @inner ℝ F a.toInner x y = @inner ℝ F b.toInner x y :=
  (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two F _ a x y).trans
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two F _ b x y).symm

/-- The L² scalar product depends on the fibre's real inner product only
through the norm. -/
private theorem l2_inner_of_fibre {α G : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup G] (a b : InnerProductSpace ℝ G) (f g : Lp G 2 μ) :
    @inner ℝ (Lp G 2 μ) (@MeasureTheory.L2.innerProductSpace α G ℝ _ m μ _ a).toInner f g =
      @inner ℝ (Lp G 2 μ) (@MeasureTheory.L2.innerProductSpace α G ℝ _ m μ _ b).toInner f g :=
  inner_of_norm (@MeasureTheory.L2.innerProductSpace α G ℝ _ m μ _ a)
    (@MeasureTheory.L2.innerProductSpace α G ℝ _ m μ _ b) f g

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
/-- Use the principal chart at δ/2, with the Green representative
already chosen by G1. The graph value is available on the padded ball
of radius r. Only the once-gated source is restricted to L. -/
theorem m1_window_root_test
    (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ C r L rG sG M₁ : ℝ} (hδ : 0 < δ)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (o : ℝ)
    (fit : ‖toCoordCLM S‖ * r < 1/2)
    (small : ∀ x ∈ ball (0 : Phys) r, ‖greenProjection S x‖ ≤ ((δ/2)/2)/(l:ℝ))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (closedBall 0 r))
    (lr : L ≤ r) (lg : L ≤ rG) (ls : L ≤ sG)
    (d : ℕ) (i : Fin (2*d+1))
    (Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    {a b D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B)
    (G : FullSpectatorFields Q b B) (ha : 0 < a) (hD : 1 ≤ D)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (cut : FieldTagCutoffs S) (U₀ : Lp Q.Carrier 2 (volume : Measure (Phys × Phys)))
    (rep : (fun z => Q.evaluation (U₀ z)) =ᵐ[volume] (E.physicalFrozenModeData hN F G cut U₀).value)
    (cx : ∀ x ∈ ball (0 : Phys) b, cut.χ (x+c) = 1)
    (cy : ∀ y ∈ ball (0 : Phys) b, cut.η (y+R) = 1)
    (hr : 0 < r) (rb : r ≤ b)
    (fineCont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R ((δ/2)/2) z.1 z.2)
      (closedBall 0 r))
    (ψ : Cutoff 3) (sψ : tsupport (⇑ψ) ⊆ ball 0 r) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 1 0 δ 2)).restrictScalars ℝ
    let W := ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .field)).restrictScalars ℝ
    PrincipalGaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q)
      (F.lp 0 Fin.elim0) T (measurableSet_ball (x := (0 : Phys)) (ε := b)) b C Z ζ
      (E.physicalFrozenModeData hN F G cut U₀) →
    TopZeroChartJet (d := d) (d+1) M₁ rG sG (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .field
        (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z))) Y →
    ∃ w : energyGraph (2*d+3) J,
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 r →
        ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
          energyValue J w x y = E.twoHolePhysicalSmoothMask c R (δ/2)
            (E.twoHoleLiftedMode hN c R Z ζ d i (x,y))) ∧
    ∃ src : Column (2*d+3) (Column 3 K),
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ ball 0 L → y ∈ ball 0 L → P (src x y) = Y [] [] (x,y)) ∧
      ∃ (A₂ : T.Carrier →L[ℝ] T.Carrier) (cw : J.comp A₂ = (tagMaskedColumn ψ W).comp J),
        let field := transverseMask (n := 2*d+3) J A₂ (tagMaskedColumn ψ W) cw
        let kin := originalDriftForcing J (twoHoleKappa Z d) (fun _ => 0) w +
          ((principalSecondTag I ζ C).comp T.toGraph.toContinuousLinearMap).compLpL 2 volume
            (energyTransverse J w)
        ∀ t : energyGraph (2*d+3) J, InteriorEnergyTest J (ball 0 r) t →
          inner ℝ w (field (field t)) = inner ℝ (kin + src) (energyValue J (field (field t))) := by
  intro Z ζ I T J P W modes jet
  have hb := hr.trans_le rb
  refine (firstLift_cut (2*d+3) hb (show b < 2*b by linarith)).elim fun θ hθ => ?_
  have plateau := hθ.2.2
  refine (E.firstLift_field_energy hN F G (half_pos hδ)
    cut U₀ μ hμ o ha hD mat ba rep cx cy hr rb small fineCont ψ sψ d i θ plateau modes).elim
    fun g h => h.2.elim fun v h' => h'.2.elim fun w h'' => ?_
  have hg := h.1
  have hv := h'.1
  have hw := h''.2.1
  have law := h''.2.2.1
  let u := energyValue J v
  have base : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) r → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) r →
      u x y = E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleGaugedColumn hN c R ζ (x,y)) := by
    have raw := E.firstLift_chart_base hN F G cut U₀ rep cx cy
    have rows := Measure.ae_ae_of_ae_prod (μ := (volume : Measure Phys)) (ν := (volume : Measure Phys))
      (p := fun z => Q.evaluation (U₀ z) = (E.physicalFrozenModeData hN F G cut U₀).value z) rep
    filter_upwards [raw,rows,hv] with x h k e hx
    filter_upwards [h (ball_subset_ball rb hx),k,e] with y p q t hy
    exact t.trans (q.symm.trans (p (ball_subset_ball rb hy)))
  have mode : ∀ᵐ x ∂volume, x ∈ ball (0 : PartialWaveSpace d) r →
      energyValue J w x = cuspGauge (twoHoleKappa Z d) x • normalizedRealMode d i u x :=
    hw.mono fun _ h hx => h (ball_subset_ball rb hx)
  let src := cuspSourceColumn (twoHoleKappa Z d) θ (jetColumn (normalizedRealMode d i g))
  have hit := E.m1_window_root_source (M₁ := M₁) hN green c R hδ Q μ hμ o fit small cont lr lg ls
    d i Y θ (fun x hx => plateau x (ball_subset_ball rb hx)) g hg jet
  refine ⟨w,E.firstLift_graph_mode hN c R Z ζ (δ/2) fit d i u (energyValue J w) base mode,
    src,hit,?_⟩
  have gate : (twoHoleColumnMult S
      (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 1 0 (δ/2) 2)).restrictScalars ℝ = W :=
    (E.m1_tower_root_gates μ hμ c R Z ζ (o+ρ) hδ Q).1
  let adm := F.firstLift_supported_mul ha hD
    (E.twoHoleGateFirst μ hμ c R Z ζ (o+ρ) 1 0 (δ/2) 2)
    (E.twoHoleGateRep_perm μ hμ c R Z ζ (o+ρ) 1 0 (δ/2) 2)
    (measurableSet_ball (x := (0 : Phys)) (ε := b)) ψ (sψ.trans (ball_subset_ball rb))
  rw [← gate]
  refine ⟨adm.choose, adm.choose_spec.1, ?_⟩
  intro field kin t ht
  exact (inner_of_norm _ _ _ _).trans ((law t ht).trans (l2_inner_of_fibre _ _ _ _))

end ThermalCrystals.Ground.GroundCell
