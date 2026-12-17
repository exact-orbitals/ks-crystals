import ThermalCrystals.Ground.OneHoleJetLiftLocalSigned
import ThermalCrystals.Ground.OneHoleJetLiftTagSecond

/-! # The gauged physical Hessian on any compact subball

The two field-power calls in tag_physical_costs use at most p+1.
The cutoff and the IMS error are evaluated before changing gauge.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private local_tag_pad from ThermalCrystals.Ground.OneHoleJetLiftLocalSigned
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private LiftRegularity.tag_tensor_law from ThermalCrystals.Ground.OneHoleJetLiftTag
open private mode_column_test from ThermalCrystals.Ground.OneHoleJetLiftMode
open private tag_physical_costs LiftRegularity.tag_second from
  ThermalCrystals.Ground.OneHoleJetLiftTagSecond

/-- Gate m+3 on the Hessian, m+2 at count q+1 on the gradient loss.
Every auxiliary cutoff has support in the prescribed ball of radius R. -/
theorem oneHole_tag_local_two {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ s : ℝ, 0 < s ∧ s ≤ ρ_c ∧ s ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ s → ∀ r : ℝ, 0 < r → r < R → ∀ p q m : ℕ,
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let W := E.oneHoleWeightRep η hη c r_obs p q
      let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+3)).restrictScalars ℝ
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      ∃ v : Column 3 (ColumnSpace S n), OneHolePhysicalTwo v B ∧
        ∀ᵐ x ∂volume, x ∈ ball 0 r → v x = K (cuspGauge Z x • b (E.chartColumn c x)) := by
  refine Exists.elim (oneHole_lift_physical_row_half M c hc hδ η hη hr hfit hclear)
    (fun s byRow => ?_)
  refine Exists.elim byRow (fun L₀ rows => ?_)
  refine Exists.elim (oneHole_shifted_form_realization_holds M c (δ/4) (by positivity))
    (fun shift byForm => ?_)
  refine Exists.elim byForm (fun L₁ form => ?_)
  refine ⟨min s (r_obs/4),lt_min rows.1 (by positivity),(min_le_left _ _).trans rows.2.1,
    min_le_right _ _,?_⟩
  intro R _ le r pos lt p q m
  have sub : ball (0 : Phys) R ⊆ ball 0 s := ball_subset_ball (le.trans (min_le_left _ _))
  have hRo : R ≤ r_obs / 4 := le.trans (min_le_right _ _)
  obtain ⟨φ,inside,flat⟩ := local_tag_pad pos lt
  obtain ⟨D,cap⟩ := cut_budget_two φ
  have hD := (abs_nonneg _).trans (cap.1 0)
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+2)) (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₂ gates => ?_)
  refine Exists.elim (tag_physical_costs M c hc hδ η hη hr hfit hclear hRo shift D p q (m+2))
    (fun B byCost => ?_)
  refine Exists.elim byCost (fun L₃ cost => ?_)
  refine Exists.elim (tag_physical_costs M c hc hδ η hη hr hfit hclear hRo shift D p (q+1) (m+1))
    (fun Y byErr => ?_)
  refine Exists.elim byErr (fun L₄ err => ?_)
  have hT : 0 ≤ oneHoleTagTwoCost C B Y := (add_nonneg cost.1 cost.1).trans (le_max_left _ _)
  refine ⟨oneHoleGaugeTwoCost Z R D (oneHoleTagTwoCost C B Y),
    max L₀ (max L₁ (max L₂ (max L₃ L₄))),
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hD) hT).trans (le_max_left _ _),?_⟩
  intro l hl hL E S n z W K b
  have h₀ := (max_le_iff.mp hL).1
  have r₁ := max_le_iff.mp (max_le_iff.mp hL).2
  have r₂ := max_le_iff.mp r₁.2
  have r₃ := max_le_iff.mp r₂.2
  as_aux_lemma =>
    refine Exists.elim E.exists_greenLocalRepresentative (fun g _ => ?_)
    refine Nonempty.elim (form.2 l hl r₁.1 E g shift le_rfl) (fun Q => ?_)
    refine Exists.elim (rows.2.2.2 l hl h₀ E g shift Q) (fun u byGrad => ?_)
    refine Exists.elim byGrad (fun du byReg => ?_)
    refine Exists.elim byReg (fun f row => ?_)
    let I := Q.evaluation.restrictScalars ℝ
    let w := energyOf I u du row.1
    let P := I.compLpL 2 volume u
    let G := parentPrimaryPole Z P + f
    let a := δ / 2 / (l : ℝ)
    let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ))
      (m+2)).restrictScalars ℝ
    let H := fun v : Q.Carrier => OneHoleLiftTest z a (δ / 4 / (l : ℝ)) (Q.evaluation v)
    have base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
        (∀ᵐ x ∂volume, H (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0 :=
      LiftRegularity.tag_tensor_law I Q.evaluation_injective' H u du row.1 G R
        (fun ψ sm cp support v hv =>
          mode_column_test (inner ℝ (∫ x, ψ x • u x) v) (modeKinetic ψ (fun i => du i))
            (∫ x, ψ x • G x) (I v) (row.2.2.2 ψ sm cp (support.trans sub) v hv))
    have rd : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (E.chartColumn c x) :=
      row.2.1.mono fun _ h hx => h (sub hx)
    let t := shift + oneHoleNuclearPart M l hl g z 0
    have ac : ∀ᵐ x ∂volume, x ∈ ball 0 R →
        f x = (t : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x) :=
      row.2.2.1.mono fun _ h hx => h (sub hx)
    refine Exists.elim (gates.2 l hl r₂.1 E g shift Q) (fun A gate => ?_)
    have target := cost.2 l hl r₃.1 E g Q w f rd ac base
    have loss := err.2 l hl r₃.2 E g Q w f rd ac base
    have bound := LiftRegularity.tag_second I H w G base A K J C gate.1 gate.2.1
      gate.2.2.2 gate.2.2.1 cost.1 target loss φ inside cap
    refine ⟨cuspSourceColumn Z φ (tagMaskedColumn φ K P),
      oneHole_axis_gauge_two Z φ inside cap bound,?_⟩
    filter_upwards [cuspSourceColumn_plateau Z φ (tagMaskedColumn φ K P) (ball 0 r) flat,
      tagMaskedColumn_ae φ K P,rd] with x h e t hx
    have masked : tagMaskedColumn φ K P x = φ x • K (P x) := e
    have one : φ x = 1 := (flat x hx).eq_of_nhds
    rw [one,one_smul] at masked
    have atGate := masked.trans (congrArg K (t (ball_subset_ball lt.le hx)))
    exact (h hx).trans ((congrArg (fun y : ColumnSpace S n => cuspGauge Z x • y) atGate).trans
      (map_smul K (cuspGauge Z x) (b (E.chartColumn c x))).symm)

end ThermalCrystals.Ground
