import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Observe

/-! # The J₀ law at the same signed W₁ entry -/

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

open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

/-- Restrict all three receiver words before estimating their remainders.
The new G2, kinetic and IMS rows already have their final orders.
The signed commutators G and S are kept with their original witnesses. -/
theorem PhysicalSecondTagFields.m2_receiver_entries
    (hn : 2 ≤ M.q*l^3) {hn' : M.q*l^3 = n+2} (green : GreenLocalRepresentative S E.cell.green)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ o : ℝ)
    {δ C a D : ℝ} {B : ℕ → ℝ} (hδ : 0 < δ)
    {Q : E.NormingExteriorForm hn' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    (d : ℕ) (i : Fin (2*d+1)) (χ : Cutoff (2*d+3)) (ω : Cutoff 3)
    {b r s r' s' L A A₁ G₁ G₂ : ℝ} (lb : L ≤ b) (lr : L ≤ r) (ls : L ≤ s)
    (lr' : L ≤ r') (ls' : L ≤ s')
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑ω) ⊆ ball (0 : Chart d) L)
    {X U Y Z₀ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → H} :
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
    M1TowerWide (d := d) b A₁ (fun z => Jδ (W (f z))) U →
    TopZeroChartJet (d := d) (d+1) G₁ r s (fun z => E.twoHoleDepthSmoothMask c R δ 2 (W (src z))) Y →
    TopZeroChartJet (d := d) (d+2) G₂ r' s' (fun z => E.twoHoleDepthSmoothMask c R δ 0 (src z)) Z₀ →
    ∀ (A₀ : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp A₀ = P.comp J),
    ∃ (A₂ : T.Carrier →L[ℝ] T.Carrier)
      (N : Column 3 H →L[ℝ] Column 3 (PiLp 2 (fun _ : Fin n × Fin 3 => H)))
      (act : J.comp A₂ = K.comp J), K.toLinearMap.IsSymmetric ∧
      (∀ z, ‖A₂ z‖^2 ≤ inner ℝ z (A₂ (A₂ z)) + ‖N (J z)‖^2) ∧
      ∀ v : List (Fin 3), v.length ≤ 2 →
      ∀ (w : energyGraph (2*d+3) J) (G : Column (2*d+3) (Column 3 H))
        (S₁ : Column (2*d+3) T.Carrier),
        M1ReceiverEquation J A₀ P cmp w (m1_box χ ω (Y [] v) + G) S₁ →
        wide.compLpL 2 volume (energyValue J w) = m1_box χ ω (m1TowerSeedSheet Lδ U [] v) →
        M1ReceiverEquation J A₂ K act w
          (m1_box χ ω (Z₀ [] v) + K.compLpL 2 volume G) (A₂.adjoint.compLpL 2 volume S₁) ∧
        TopZeroHasRows (d+2) (m1_box χ ω (Z₀ [] v)) (topZeroBoxCost χ ω |G₂|) ∧
        K.compLpL 2 volume (energyValue J w) = K.compLpL 2 volume (m1_box χ ω (X [] v)) ∧
        TopZeroHasRows (d+3) (K.compLpL 2 volume (energyValue J w)) (topZeroBoxCost χ ω |A|) ∧
        TopZeroHasRows (d+3) (N.compLpL 2 volume (energyValue J w))
          (fun a => topZeroIMSCost Λ (4*δ) * topZeroBoxCost χ ω |A| a) := by
  intro f src W Jδ Lδ wide P K I T J bare measured one two A₀ cmp
  have g := F.m2_receiver_gate (c := c) (R := R) ha hD hδ
  refine g.elim fun A₂ g => g.elim fun N g => ?_
  have act : J.comp A₂ = K.comp J := g.1
  have sym : K.toLinearMap.IsSymmetric := g.2.1
  have ims : ∀ z, ‖A₂ z‖^2 ≤ inner ℝ z (A₂ (A₂ z)) + ‖N (J z)‖^2 := g.2.2.1
  have price : ‖N‖ ≤ topZeroIMSCost Λ (4*δ) := g.2.2.2.1
  have norm : ‖K‖ ≤ 1 := g.2.2.2.2.1
  have absorb : (((E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ).compLpL
      2 (volume : Measure Phys)).comp K = K := g.2.2.2.2.2.1
  have ret : K.comp (((E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ).compLpL
      2 (volume : Measure Phys)) = K := g.2.2.2.2.2.2.1
  have loss : N.comp (((E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ).compLpL
      2 (volume : Measure Phys)) = N := g.2.2.2.2.2.2.2
  have unit := E.twoHoleWeightW1Mul_one μ c R Z ζ o
  have peq : P = ((E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ).compLpL
      2 (volume : Measure Phys) := by
    have eq : (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o 0 0 δ 2)).restrictScalars ℝ =
        (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ := by
      refine ContinuousLinearMap.ext fun z => ?_
      have hit := (mode_gate E μ hμ c R Z ζ o hδ .one).2 z
      change twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o 0 0 δ 2) z =
        E.twoHolePhysicalSmoothMask c R (2*δ) (E.twoHoleWeightW1Mul μ c R Z ζ o .one z) at hit
      exact hit.trans
        (congrArg (fun T : H →L[ℂ] H => E.twoHolePhysicalSmoothMask c R (2*δ) (T z)) unit)
    exact congrArg (fun T : H →L[ℝ] H => T.compLpL 2 (volume : Measure Phys)) eq
  have pass : P.comp K = K := (congrArg (fun T => T.comp K) peq).trans absorb
  have inj : Function.Injective J :=
    (energyValue_injective I (physicalEvaluation_injective Q)).comp T.toGraph.injective
  refine ⟨A₂,N,act,sym,ims,?_⟩
  intro v hv w G S₁ law read
  have src := E.m2_receiver_source hn green μ c R Z ζ o hδ d i χ ω lr ls lr' ls'
    sub v hv one two
  have hit : K.compLpL 2 volume (m1_box χ ω (Y [] v)) = m1_box χ ω (Z₀ [] v) := src.1
  have localLaw := m2_receiver_retest J inj A₀ A₂ P K cmp act pass sym w _ S₁ law
  have e : K.compLpL 2 volume (m1_box χ ω (Y [] v) + G) =
      m1_box χ ω (Z₀ [] v) + K.compLpL 2 volume G :=
    (map_add _ _ _).trans (congrArg (· + K.compLpL 2 volume G) hit)
  have inside := sub.trans (ball_subset_ball lb)
  have obs := E.m2_receiver_observation μ c R Z ζ o δ d χ ω inside f v hv
    (energyValue J w) K norm ret bare measured read
  have limit := (E.m2_receiver_observation μ c R Z ζ o δ d χ ω inside f v hv
    (energyValue J w) N price loss bare measured read).2
  exact ⟨(congrArg (fun y => M1ReceiverEquation J A₂ K act w y
      (A₂.adjoint.compLpL 2 volume S₁)) e).mp localLaw, src.2, obs.1,
    (congrArg (TopZeroHasRows (d+3) (K.compLpL 2 volume (energyValue J w)))
      (funext fun a => one_mul (topZeroBoxCost χ ω |A| a))).mp obs.2, limit⟩

end ThermalCrystals.Ground.GroundCell
