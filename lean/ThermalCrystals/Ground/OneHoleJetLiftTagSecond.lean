import ThermalCrystals.Ground.OneHoleJetLiftSignedTrace

/-! # Second derivatives on the original three-dimensional tag

Keep the raw quarter-width chart representative through both energy
estimates. Only after the kinetic estimate do we use its values on the
inner ball. The successively weaker gates use one additional count each.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private tag_window_cost tag_window_inputs from ThermalCrystals.Ground.OneHoleJetLiftTagBudget
open private mode_column_test from ThermalCrystals.Ground.OneHoleJetLiftMode
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private local_chart_error from ThermalCrystals.Ground.OneHoleJetLiftBudget
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private pole_cost from ThermalCrystals.Ground.OneHoleJetLiftTag
open private scaled_lift from ThermalCrystals.Ground.OneHoleJetLiftSecond

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- The cutoff, its first derivatives and its second derivatives can all
use the same mass estimate. The gradient uses one derivative of the cutoff. -/
def OneHoleTagCosts (I : V →L[ℝ] H) (w : energyGraph 3 I) (G : Column 3 H)
    (K : H →L[ℝ] H) (R D B : ℝ) : Prop :=
  ∀ ψ : Cutoff 3, tsupport (⇑ψ) ⊆ ball 0 R → (∀ x, |ψ x| ≤ D) →
    ‖tagMaskedColumn ψ K (energyValue I w)‖ ≤ B ∧
    ((∀ i x, |cutDeriv i ψ x| ≤ D) →
      ‖tagMaskedColumn ψ K G‖ ≤ B ∧ ∀ i, ‖tagMaskedColumn ψ K (energyGradient I i w)‖ ≤ B)

private theorem tag_force_cost (I : V →L[ℝ] H) (H₀ : V → Prop) (w : energyGraph 3 I)
    (Z R : ℝ) (f : Column 3 H)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
      (∀ᵐ x ∂volume, H₀ (energyTransverse I θ x)) →
      EnergyEquationAt I w θ (parentPrimaryPole Z (energyValue I w) + f) 0)
    (A : V →L[ℝ] V) (K J : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : V, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖J (I v)‖ ^ 2)
    (range : ∀ v, H₀ (A (A v))) (χ : Cutoff 3) (inside : tsupport (⇑χ) ⊆ ball 0 R)
    {B : ℝ} (src : ‖tagMaskedColumn χ K f‖ ≤ B)
    (val : ‖tagMaskedColumn χ K (energyValue I w)‖ ≤ B)
    (der : ∀ i, ‖tagMaskedColumn (cutDeriv i χ) K (energyValue I w)‖ ≤ B)
    (err : ‖tagMaskedColumn χ J (energyValue I w)‖ ≤ B) :
    let T := Real.sqrt (7*B^2 + (6 * |Z| * B)^2)
    ‖tagMaskedColumn χ K (parentPrimaryPole Z (energyValue I w) + f)‖ ≤ 6 * |Z| * T + B ∧
    ∀ i, ‖tagMaskedColumn χ K (energyGradient I i w)‖ ≤ Real.sqrt 2 * T + B := by
  intro T
  let G := parentPrimaryPole Z (energyValue I w) + f
  let t := ‖cutEnergy I χ (transverseMask I A K compat w)‖
  have raw := oneHole_lift_base_energy I H₀ w G (ball 0 R) base A K J compat sym ims range χ inside
  have force : ‖tagMaskedColumn χ K G‖ ≤ 6 * |Z| * t + B := by
    unfold G
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (pole_cost I w A K compat Z χ) src)
  have loss : (∑ i, ‖tagMaskedColumn (cutDeriv i χ) K (energyValue I w)‖^2) ≤ 3 * B^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (der i) 2)
  have quad : t^2 ≤ (6 * |Z| * t + B)*B + (1/2 : ℝ)*(3*B^2) + B^2 :=
    raw.trans (add_le_add (add_le_add
      (mul_le_mul force val (norm_nonneg _) ((norm_nonneg _).trans force))
      (mul_le_mul_of_nonneg_left loss (by norm_num)))
      (pow_le_pow_left₀ (norm_nonneg _) err 2))
  have cap : t ≤ Real.sqrt (7*B^2 + (6 * |Z| * B)^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [quad,sq_nonneg (t - 6 * |Z| * B)]
  refine ⟨force.trans (add_le_add (mul_le_mul_of_nonneg_left cap (by positivity)) le_rfl),?_⟩
  intro i
  exact (oneHole_lift_cut_gradient I w A K compat χ i).trans
    (add_le_add (mul_le_mul_of_nonneg_left cap (Real.sqrt_nonneg _)) (der i))

private theorem tag_loss (I : V →L[ℝ] H) (w : energyGraph 3 I) (G : Column 3 H)
    (J : H →L[ℝ] H) {R D B : ℝ} (paid : OneHoleTagCosts I w G J R D B)
    (φ : Cutoff 3) (sub : tsupport (⇑φ) ⊆ ball 0 R) (hφ : OneHoleCutBudget φ D) (i : Fin 3) :
    ‖J.compLpL 2 volume (energyGradient I i (cutEnergy I φ w))‖ ≤ B+B := by
  have hi : tsupport (⇑(cutDeriv i φ)) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
  rw [cutEnergy_gradient,map_add,cutColumn_compLp,cutColumn_compLp]
  exact (norm_add_le _ _).trans (add_le_add (paid _ hi (hφ.2.1 i)).1
    (((paid _ sub hφ.1).2 hφ.2.1).2 i))

/-- The compact physical representative and its two weak rows are bounded
in the ambient column space on the entire tag space. -/
def OneHolePhysicalTwo (v : Column 3 H) (T : ℝ) : Prop :=
  ∃ (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H),
    HasHilbertWeakGradientN v (fun i => g i) ∧
    (∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) ∧
    ‖v‖ ≤ T ∧ (∀ i, ‖g i‖ ≤ T) ∧ ∀ i j, ‖p i j‖ ≤ T

def oneHoleTagTwoCost (C B Y : ℝ) : ℝ :=
  max (B+B) (Real.sqrt 2 * (Real.sqrt 2 * (B + ((3:ℕ):ℝ) * (B+(1/2)*B)) + Real.sqrt C * (Y+Y)))

private theorem tag_second (I : V →L[ℝ] H) (H₀ : V → Prop)
    (w : energyGraph 3 I) (G : Column 3 H) {R : ℝ}
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
      (∀ᵐ x ∂volume, H₀ (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : V →L[ℝ] V) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : V, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖(Real.sqrt C • J) (I v)‖ ^ 2)
    (range : ∀ v, H₀ (A (A v))) {D B Y : ℝ} (hB : 0 ≤ B)
    (target : OneHoleTagCosts I w G K R D B) (loss : OneHoleTagCosts I w G J R D Y)
    (φ : Cutoff 3) (sub : tsupport (⇑φ) ⊆ ball 0 R) (hφ : OneHoleCutBudget φ D) :
    OneHolePhysicalTwo (tagMaskedColumn φ K (energyValue I w)) (oneHoleTagTwoCost C B Y) := by
  have dir (ψ : Cutoff 3) (h : tsupport (⇑ψ) ⊆ ball 0 R) (i : Fin 3) :
      tsupport (⇑(cutDeriv i ψ)) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans h
  have comm := local_chart_error I A K compat w φ (B := B)
    (fun i => ((target _ (dir φ sub i) (hφ.2.1 i)).2 (hφ.2.2 i)).2 i)
    (fun i => (target _ (dir _ (dir φ sub i) i) (hφ.2.2 i i)).1)
  have err (i : Fin 3) : ‖(Real.sqrt C • J).compLpL 2 volume
      (energyGradient I i (cutEnergy I φ w))‖ ≤ Real.sqrt C * (Y+Y) := by
    rw [scaled_lift,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (tag_loss I w G J loss φ sub hφ i) (Real.sqrt_nonneg _)
  obtain ⟨g,p,h,hg,cost⟩ := oneHole_cut_hessian I H₀ w G (ball 0 R) base
    A K (Real.sqrt C • J) compat sym ims range φ sub ((target _ sub hφ.1).2 hφ.2.1).1 comm err
  have weak := weakGradient_fiber K _ _ (energyValue_gradient I (cutEnergy I φ w))
  rw [cutEnergy_value,cutColumn_compLp] at weak
  refine ⟨g,p,h,hg,(target _ sub hφ.1).1.trans
    ((le_add_of_nonneg_right hB).trans (le_max_left _ _)),?_,?_⟩
  · intro i
    have same := tendsto_nhds_unique (difference_tendsto _ _ h i) (difference_tendsto _ _ weak i)
    rw [same]
    exact (tag_loss I w G K target φ sub hφ i).trans (le_max_left _ _)
  · intro i j
    exact (cost i j).trans (le_max_right _ _)

end LiftRegularity

private theorem tag_physical_costs {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hRo : R ≤ r_obs / 4) (shift D : ℝ) (p q m : ℕ) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let r := δ / 2 / (l : ℝ)
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z r W (m+1)).restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        ∀ (w : energyGraph 3 I) (f : Column 3 (ColumnSpace S n)),
          let P := energyValue I w
          let G := parentPrimaryPole Z P + f
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)) →
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            f x = (t : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x)) →
          (∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
            (∀ᵐ x ∂volume, OneHoleLiftTest z r (δ / 4 / (l : ℝ))
              (Q.evaluation (energyTransverse I θ x))) → EnergyEquationAt I w θ G 0) →
          OneHoleTagCosts I w G K R D B := by
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q m) (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₂ gates => ?_)
  refine Exists.elim (oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R p q)
    (fun U byValue => ?_)
  refine Exists.elim byValue (fun L₃ val => ?_)
  refine Exists.elim (oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R p (q+1))
    (fun V byErr => ?_)
  refine Exists.elim byErr (fun L₄ err => ?_)
  refine Exists.elim (oneHole_lift_regular_mass M c hc hδ η hη hr hfit hclear hRo shift p q)
    (fun T bySource => ?_)
  refine Exists.elim bySource (fun L₅ src => ?_)
  let B := max (Real.sqrt (D^2 * U)) (max (Real.sqrt (C * (D^2 * V))) (Real.sqrt (D^2 * T)))
  let X := Real.sqrt (7*B^2 + (6 * |Z| * B)^2)
  let Y := max (6 * |Z| * X + B) (Real.sqrt 2 * X + B)
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  refine ⟨max B Y,max (max L₂ L₃) (max L₄ L₅),hB.trans (le_max_left _ _),?_⟩
  intro l hl hL E g Q S n z I a W K t w f P G rd ac base ψ inside hψ
  have h23 := max_le_iff.mp (max_le_iff.mp hL).1
  have h45 := max_le_iff.mp (max_le_iff.mp hL).2
  have value := val.2 l hl h23.2 E P rd (m+1)
  have mass : ‖tagMaskedColumn ψ K P‖ ≤ B :=
    (Real.le_sqrt_of_sq_le (tag_window_cost ψ K P inside hψ val.1 value)).trans (le_max_left _ _)
  refine ⟨mass.trans (le_max_left _ _),?_⟩
  intro dψ
  let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ))
    m).restrictScalars ℝ
  let H := fun v : Q.Carrier => OneHoleLiftTest z a (δ / 4 / (l : ℝ)) (Q.evaluation v)
  have paid := tag_window_inputs ψ K J P f
    (fun v => gateCLM S n W (oneHoleSmoothMask S n z a v))
    (oneHole_lift_power_contract (S := S) z a W (m+1)) inside hψ dψ
    gates.1 val.1 err.1 src.1 value (err.2 l hl h45.1 E P rd m) (src.2 l hl h45.2 E g P f rd ac)
  refine Exists.elim (gates.2 l hl h23.1 E g shift Q) (fun A gate => ?_)
  have force := LiftRegularity.tag_force_cost I H w Z R f base A K (Real.sqrt C • J)
    gate.1 gate.2.1 gate.2.2.2 gate.2.2.1 ψ inside (B := B) paid.1 mass paid.2.2.1 paid.2.2.2
  exact ⟨force.1.trans ((le_max_left _ _).trans (le_max_right _ _)), fun i =>
    (force.2 i).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

open private LiftRegularity.tag_tensor_law from ThermalCrystals.Ground.OneHoleJetLiftTag

/-- A compact H² representative of the weighted physical chart. The radius
is common to all gate powers, and the bound precedes the cell. -/
theorem oneHole_tag_second_budget {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ p q m : ℕ,
      ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+3)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ v : Column 3 (ColumnSpace S n), OneHolePhysicalTwo v B ∧
          ∀ᵐ x ∂volume, x ∈ ball 0 r → v x = K (b (E.chartColumn c x)) := by
  refine Exists.elim (oneHole_lift_physical_row_half M c hc hδ η hη hr hfit hclear)
    (fun s byRow => ?_)
  refine Exists.elim byRow (fun L₀ rows => ?_)
  refine Exists.elim (oneHole_shifted_form_realization_holds M c (δ/4) (by positivity))
    (fun shift byForm => ?_)
  refine Exists.elim byForm (fun L₁ form => ?_)
  let R := min s (r_obs/4)
  have hR : 0 < R := lt_min rows.1 (by positivity)
  have hRo : R ≤ r_obs / 4 := min_le_right _ _
  have sub : ball (0 : Phys) R ⊆ ball 0 s := ball_subset_ball (min_le_left _ _)
  let core : ContDiffBump (0 : Phys) := ⟨R/2,3*R/4,half_pos hR,by linarith only [hR]⟩
  let φ : Cutoff 3 := ⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩
  have inside : tsupport (⇑φ) ⊆ ball 0 R := by
    change tsupport (⇑core) ⊆ ball (0 : Phys) R
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change 3*R/4 < R; linarith only [hR])
  refine Exists.elim (cut_budget_two φ) (fun D cap => ?_)
  have le : R/2 ≤ R := half_le_self hR.le
  refine ⟨R/2,half_pos hR,le.trans ((min_le_left _ _).trans rows.2.1),le.trans hRo,?_⟩
  intro p q m
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+2)) (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₂ gates => ?_)
  refine Exists.elim (tag_physical_costs M c hc hδ η hη hr hfit hclear hRo shift D p q (m+2))
    (fun B byCost => ?_)
  refine Exists.elim byCost (fun L₃ cost => ?_)
  refine Exists.elim (tag_physical_costs M c hc hδ η hη hr hfit hclear hRo shift D p (q+1) (m+1))
    (fun Y byErr => ?_)
  refine Exists.elim byErr (fun L₄ err => ?_)
  refine ⟨oneHoleTagTwoCost C B Y,max L₀ (max L₁ (max L₂ (max L₃ L₄))),
    (add_nonneg cost.1 cost.1).trans (le_max_left _ _),?_⟩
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
    refine ⟨tagMaskedColumn φ K P,bound,?_⟩
    filter_upwards [tagMaskedColumn_ae φ K P,rd] with x e h hx
    have masked : tagMaskedColumn φ K P x = φ x • K (P x) := e
    have one : φ x = 1 := (core.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
    rw [one,one_smul] at masked
    exact masked.trans (congrArg K (h (ball_subset_ball le hx)))

end ThermalCrystals.Ground
