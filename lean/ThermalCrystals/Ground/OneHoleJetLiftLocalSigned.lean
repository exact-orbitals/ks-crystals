import ThermalCrystals.Ground.OneHoleJetLiftSignedTop
import ThermalCrystals.Ground.OneHoleJetLiftAxisGauge

/-! # The actual gauged first row with no extra field power

Use the signed kinetic estimate before introducing the cusp gauge.
Both scalar cutoffs are supported in the original open ball. The
bound holds on any prescribed compact subball and all half gates.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private tag_window_cost from ThermalCrystals.Ground.OneHoleJetLiftTagBudget
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private LiftRegularity.gaugeRow LiftRegularity.gauge_weak LiftRegularity.gauge_first LiftRegularity.gauge_le from
  ThermalCrystals.Ground.OneHoleJetLiftAxisGauge

private theorem local_tag_pad {r R : ℝ} (hr : 0 < r) (lt : r < R) :
    ∃ χ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R ∧
      ∀ x ∈ ball (0:Phys) r, ⇑χ =ᶠ[𝓝 x] fun _ => 1 := by
  let b : ContDiffBump (0 : Phys) := ⟨r,(r+R)/2,hr,by linarith⟩
  let χ : Cutoff 3 := ⟨b,b.contDiff,b.hasCompactSupport,fun _ _ => trivial⟩
  refine ⟨χ,?_,fun _ hx => b.eventuallyEq_one_of_mem_ball hx⟩
  change tsupport (⇑b) ⊆ ball (0 : Phys) R
  rw [b.tsupport_eq]
  exact closedBall_subset_ball (by change (r+R)/2 < R; linarith)

private theorem local_tag_gauge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (Z : ℝ) (χ : Cutoff 3) {R D T : ℝ}
    (inside : tsupport (⇑χ) ⊆ ball 0 R) (hχ : ∀ x, |χ x| ≤ D)
    (dχ : ∀ i x, |cutDeriv i χ x| ≤ D)
    (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (wu : HasHilbertWeakGradientN u (fun i => g i))
    (bu : ‖u‖ ≤ T) (bg : ∀ i, ‖g i‖ ≤ T) :
    let B := max (Real.exp (|Z| * R)*D*T) (oneHoleGaugeFirstCost Z R D T)
    ‖cuspSourceColumn Z χ u‖ ≤ B ∧ OneHoleGradient (cuspSourceColumn Z χ u) B := by
  let m := Real.exp (|Z| * R)*D*T
  let d := oneHoleGaugeFirstCost Z R D T
  have mass := LiftRegularity.gauge_le Z χ inside hχ u bu
  have weak := LiftRegularity.gauge_weak Z χ u g wu
  have first := LiftRegularity.gauge_first Z χ inside hχ dχ u g bu bg
  have grad : OneHoleGradient (cuspSourceColumn Z χ u) (max m d) :=
    ⟨LiftRegularity.gaugeRow Z χ u g, weak, fun i => (first i).trans (le_max_right m d)⟩
  exact ⟨mass.trans (le_max_left m d), grad⟩

/-- The inputs are the mass at (p,q) and the signed gradient, whose
only other mass is at (p,q+1) with one fewer half mask. -/
theorem oneHole_tag_local_signed {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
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
      let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+1)).restrictScalars ℝ
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      ∃ v : Column 3 (ColumnSpace S n), ‖v‖ ≤ B ∧ OneHoleGradient v B ∧
        ∀ᵐ x ∂volume, x ∈ ball 0 r → v x = K (cuspGauge Z x • b (E.chartColumn c x)) := by
  obtain ⟨s,hs,hc',ho,top⟩ := oneHole_tag_signed_top M c hc hδ η hη hr hfit hclear
  refine ⟨s,hs,hc',ho,?_⟩
  intro R hR le r pos lt p q m
  obtain ⟨χ,inside,flat⟩ := local_tag_pad pos lt
  obtain ⟨D,hχ,dχ,_⟩ := cut_budget_two χ
  obtain ⟨Y,L₁,hY,signed⟩ := top R hR le χ inside p q m
  obtain ⟨U,L₂,hU,mass⟩ := oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R p q
  let X := Real.sqrt (D^2*U)
  let T := X+Y
  have hD := (abs_nonneg _).trans (hχ 0)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hT : 0 ≤ T := add_nonneg hX hY
  refine ⟨max (Real.exp (|Z| * R)*D*T) (oneHoleGaugeFirstCost Z R D T),max L₁ L₂,
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hD) hT).trans (le_max_left _ _),?_⟩
  intro l hl hL E S n z W K b
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hL
  obtain ⟨P,du,weak,read,cost⟩ := signed l hl l₁ E
  have val (ψ : Cutoff 3) (sub : tsupport (⇑ψ) ⊆ ball 0 R) (cap : ∀ x, |ψ x| ≤ D) :
      ‖tagMaskedColumn ψ K P‖ ≤ X :=
    Real.le_sqrt_of_sq_le (tag_window_cost ψ K P sub cap hU (mass l hl l₂ E P read (m+1)))
  let u := tagMaskedColumn χ K P
  let g := fun i => tagMaskedColumn (cutDeriv i χ) K P + tagMaskedColumn χ K (du i)
  have wu : HasHilbertWeakGradientN u (fun i => g i) :=
    cutColumn_gradient χ (K.compLpL 2 volume P) (fun i => K.compLpL 2 volume (du i))
      (weakGradient_fiber K P du weak)
  have bu : ‖u‖ ≤ T := (val χ inside hχ).trans (le_add_of_nonneg_right hY)
  have bg (i : Fin 3) : ‖g i‖ ≤ T := by
    have sub : tsupport (⇑(cutDeriv i χ)) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans inside
    exact (norm_add_le _ _).trans (add_le_add (val _ sub (dχ i)) (cost i))
  have packed := local_tag_gauge Z χ inside hχ dχ u g wu bu bg
  have htrace : ∀ᵐ x ∂volume, x ∈ ball 0 r →
      cuspSourceColumn Z χ u x = K (cuspGauge Z x • b (E.chartColumn c x)) := by
    filter_upwards [cuspSourceColumn_plateau Z χ u (ball 0 r) flat,
      tagMaskedColumn_ae χ K P, read] with x h e a
    intro hx
    have one : χ x = 1 := (flat x hx).eq_of_nhds
    have ux : u x = K (P x) := by
      change u x = χ x • K (P x) at e
      rwa [one, one_smul] at e
    have masked : P x = b (E.chartColumn c x) := by
      change P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)
      exact a (ball_subset_ball lt.le hx)
    rw [h hx, ux, masked]
    exact (map_smul K (cuspGauge Z x) (b (E.chartColumn c x))).symm
  exact ⟨cuspSourceColumn Z χ u, packed.1, packed.2, htrace⟩

end ThermalCrystals.Ground
