import ThermalCrystals.Ground.OneHoleJetLiftLocalTwo
import ThermalCrystals.Ground.OneHoleJetLiftLocalIncrement
import ThermalCrystals.Ground.OneHoleJetLiftAxisMixed
import ThermalCrystals.Ground.OneHoleJetLiftThree
import ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge

/-! # Physical H³ with field powers p and p+1 only

The last difference lands on the test. The differentiated signed
increment takes a single derivative at p+1. Both the target and the
IMS error use the physical Hessian at p. The final cutoff is arbitrary
with compact support in the original chart.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cut_budget_three from ThermalCrystals.Ground.OneHoleJetLiftThree
attribute [local instance] InnerProductSpace.complexToReal

open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private local_tag_pad from ThermalCrystals.Ground.OneHoleJetLiftLocalSigned

private theorem local_three_mask_read {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) (P V : Column 3 H) {U : Set Phys}
    (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (P x))
    (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U)
    (g : Phys → H) (rep : ∀ᵐ x ∂volume, x ∈ U → V x = g x) :
    ∀ᵐ x ∂volume, tagMaskedColumn φ K P x = φ x • g x := by
  rw [oneHole_coord_match K P V same φ inside]
  filter_upwards [cutColumn_ae φ V,rep] with x cut hx
  change cutColumn φ V x = φ x • V x at cut
  refine cut.trans ?_
  by_cases h : x ∈ U
  · exact congrArg (fun y : H => φ x • y) (hx h)
  · have zero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun t => h (inside t))
    rw [zero,zero_smul,zero_smul]

/-- At p+2 this uses at most p+3. No new radius restriction is placed
on the support of φ inside the given open ball. -/
theorem oneHole_tag_local_three_cut {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ s : ℝ, 0 < s ∧ s ≤ ρ_c ∧ s ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ s → ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ ball 0 R →
    ∀ p q m : ℕ,
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let W := E.oneHoleWeightRep η hη c r_obs p q
      let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      ∃ v : Column 3 (ColumnSpace S n), OneHolePhysicalThree v B ∧
        ∀ᵐ x ∂volume, v x = φ x • K (cuspGauge Z x • b (E.chartColumn c x)) := by
  obtain ⟨s,L₀,hs,hsc,hso,row⟩ := oneHole_tag_gauged_row M c hc hδ η hη hr hfit hclear
  obtain ⟨shift,L₁,_,form⟩ := oneHole_shifted_form_realization_holds M c (δ/4) (by positivity)
  obtain ⟨N,_,L₂,nuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  obtain ⟨s₁,h₁,_,_,two⟩ := oneHole_tag_local_two M c hc hδ η hη hr hfit hclear
  obtain ⟨s₂,h₂,_,_,inc⟩ := oneHole_tag_local_increment M c hc hδ η hη hr hfit hclear
  refine ⟨min s (min s₁ s₂),lt_min hs (lt_min h₁ h₂),(min_le_left _ _).trans hsc,
    (min_le_left _ _).trans hso,?_⟩
  intro R hR le φ sub p q m
  obtain ⟨le₀,le₁,le₂⟩ := (show R ≤ s ∧ R ≤ s₁ ∧ R ≤ s₂ by
    simpa only [le_min_iff] using le)
  obtain ⟨r,pos,lt,inside⟩ := LiftRegularity.cutoff_smaller_radius φ hR sub
  obtain ⟨D,f,d,e,u⟩ := cut_budget_three φ
  have cap : OneHoleCutBudget φ D := ⟨f,d,e⟩
  have first : ∀ i, OneHoleCutBudget (cutDeriv i φ) D := fun i => ⟨d i,e i,u i⟩
  obtain ⟨C,L₃,_,gate⟩ := oneHole_lift_power_gate M c hδ η hη r_obs p q (m+3)
  obtain ⟨B,L₄,hB,value⟩ := two R hR le₁ r pos lt p q (m+1)
  obtain ⟨Y,L₅,_,err⟩ := two R hR le₁ r pos lt p (q+1) m
  obtain ⟨T,L₆,src⟩ := inc R hR le₂ r pos lt p q m D
  have hD := (abs_nonneg _).trans (f 0)
  refine ⟨oneHoleAxisThreeCost Z D B (|shift|+N) (3*T) C Y,
    max L₀ (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆))))),
    (mul_nonneg hD hB).trans (le_max_left _ _),?_⟩
  intro l hl hL E S n z W K b
  obtain ⟨l₀,l₁,l₂,l₃,l₄,l₅,l₆⟩ :=
    (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l ∧ L₄ ≤ l ∧ L₅ ≤ l ∧ L₆ ≤ l by
      simpa only [max_le_iff] using hL)
  obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
  obtain ⟨Q⟩ := form l hl l₁ E g shift le_rfl
  obtain ⟨v,A,read,act,law⟩ := row r pos (lt.le.trans le₀) l hl l₀ E g shift Q
  let I := Q.evaluation.restrictScalars ℝ
  let a := δ / 2 / (l : ℝ)
  let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ))
    (m+3)).restrictScalars ℝ
  let H := fun v : Q.Carrier => OneHoleLiftTest z a (δ / 4 / (l : ℝ)) (Q.evaluation v)
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₂ E.cell.green_eq g))
  obtain ⟨L,compat,sym,range,ims⟩ := gate l hl l₃ E g shift Q
  obtain ⟨V,hv,rv⟩ := value l hl l₄ E
  obtain ⟨y,hy,ry⟩ := err l hl l₅ E
  have same : ∀ᵐ x ∂volume, x ∈ ball 0 r → V x = K (energyValue I v x) := by
    filter_upwards [read,rv] with x a₀ a₁ hx
    rw [a₀ hx]
    exact a₁ hx
  have loss : ∀ᵐ x ∂volume, x ∈ ball 0 r → y x = J (energyValue I v x) := by
    filter_upwards [read,ry] with x a₀ a₁ hx
    rw [a₀ hx]
    exact a₁ hx
  have pay := src l hl l₆ E t (energyValue I v) A read act φ inside cap
  refine ⟨_,oneHole_axis_three_cut I H v A (ball 0 r) Z t law L K J C compat sym ims range
    φ inside cap first V y same loss hv hy ht pay,?_⟩
  exact local_three_mask_read K (energyValue I v) V same φ inside
    (fun x => K (cuspGauge Z x • b (E.chartColumn c x))) rv

/-- Match the gauged physical column on any prescribed smaller ball. -/
theorem oneHole_tag_local_three {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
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
      let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      ∃ v : Column 3 (ColumnSpace S n), OneHolePhysicalThree v B ∧
        ∀ᵐ x ∂volume, x ∈ ball 0 r → v x = K (cuspGauge Z x • b (E.chartColumn c x)) := by
  obtain ⟨s,h,c₀,o,cut⟩ := oneHole_tag_local_three_cut M c hc hδ η hη hr hfit hclear
  refine ⟨s,h,c₀,o,?_⟩
  intro R hR le r pos lt p q m
  obtain ⟨φ,inside,flat⟩ := local_tag_pad pos lt
  obtain ⟨B,L,hB,paid⟩ := cut R hR le φ inside p q m
  refine ⟨B,L,hB,?_⟩
  intro l hl hL E S n z W K b
  obtain ⟨v,cost,rep⟩ := paid l hl hL E
  refine ⟨v,cost,?_⟩
  filter_upwards [rep] with x e hx
  rw [e,show φ x = 1 from (flat x hx).eq_of_nhds,one_smul]

end ThermalCrystals.Ground
