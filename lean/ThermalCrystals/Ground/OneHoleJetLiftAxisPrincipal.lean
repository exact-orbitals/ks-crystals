import ThermalCrystals.Ground.OneHoleJetLiftAxisPrivate
import ThermalCrystals.Ground.OneHoleJetLiftAxisSource
import ThermalCrystals.Ground.OneHoleJetLiftAxisThree
import ThermalCrystals.Ground.OneHoleJetLiftDoubleSigned

/-! # Physical principal product of the fifth signed test

All cutoffs and moment indices precede the cell. The principal column
has the reciprocal-field weight (m+5,p+1,q). Its own IMS error has
(m+4,p+1,q+1). The multiplier restores (m+6,p,q) before projection.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

open private axis_caps axis_forget from ThermalCrystals.Ground.OneHoleJetLiftAxisPrivate

-- Compare the two representatives before inserting any shifted carrier.
private theorem axis_mask_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (χ : Cutoff 3) (K : H →L[ℝ] H) (U V : Column 3 H) {f : Phys → H} {R : ℝ}
    (inside : tsupport (⇑χ) ⊆ ball 0 R)
    (hu : ∀ᵐ x ∂volume, x ∈ tsupport (⇑χ) → U x = f x)
    (hv : ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = f x) :
    tagMaskedColumn χ K U = tagMaskedColumn χ K V := by
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae χ K U, tagMaskedColumn_ae χ K V, hu, hv]
    with x a b u v
  rw [a,b]
  by_cases hx : x ∈ tsupport (⇑χ)
  · rw [u hx, v (inside hx)]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

private theorem axis_match_on_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) (U V : Column 3 H) {f : Phys → H} {R r : ℝ} (hr : R ≤ r)
    (hu : ∀ᵐ x ∂volume, x ∈ ball 0 R → U x = f x)
    (hv : ∀ᵐ x ∂volume, x ∈ ball 0 r → V x = K (f x)) :
    ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (U x) := by
  filter_upwards [hu, hv] with x a b hx
  exact (b (ball_subset_ball hr hx)).trans (congrArg K (a hx).symm)

set_option maxHeartbeats 2400000 in
/-- Any representative of the original gauged row may be used. The
estimate holds for every weak Hessian of its exact compact column,
including the Hessian picked by oneHole_double_increment_hessian. -/
theorem oneHole_axis_principal {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧
    ∀ χ ζ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R → tsupport (⇑ζ) ⊆ ball 0 (r_obs/4) →
      (∀ x ∈ tsupport (⇑χ), ζ x = 1) → ∀ p q m : ℕ,
    ∃ (X B : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      let K := (oneHoleLiftGateMap S z a
        (E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q) (m+5)).restrictScalars ℝ
      let L := (gateCLM S n (oneHoleSmoothRep z a n *
        E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
      let β := E.oneHoleIncrementRep η hη c
      ∀ U : Column 3 (ColumnSpace S n),
        (∀ᵐ x ∂volume, x ∈ tsupport (⇑χ) → U x = cuspGauge Z x • b (E.chartColumn c x)) →
        let W := tagMaskedColumn χ K U
        OneHolePhysicalThree W X ∧
        ∀ P : Fin 3 → Fin 3 → Column 3 (ColumnSpace S n), OneHoleHessianRows W P →
          ∀ (u v i k : Fin 3) (s h : ℝ),
          ∃ f : Column 3 (ColumnSpace S n), ‖f‖ ≤ B ∧ ∀ᵐ x ∂volume,
            f x = oneHoleSignedCompactOp L ζ β x (oneHoleDouble i k s h (P u v) x) := by
  refine Exists.elim (oneHole_tag_gauged_row M c hc hδ η hη hr hfit hclear)
    (fun s byRow => ?_)
  refine Exists.elim byRow (fun L₁ rows => ?_)
  have hs := rows.1
  have hsc := rows.2.1
  have hso := rows.2.2.1
  have row := rows.2.2.2
  refine Exists.elim (oneHole_shifted_form_realization_holds M c (δ/4) (by positivity))
    (fun shift byForm => ?_)
  refine Exists.elim byForm (fun L₂ forms => ?_)
  have form := forms.2
  refine Exists.elim (exists_oneHoleNuclearPart_zero_bound M c hc) (fun N byNuc => ?_)
  refine Exists.elim byNuc.2 (fun L₃ nuc => ?_)
  refine Exists.elim (oneHole_axis_three M c hc hδ η hη hr hfit hclear) (fun r byThree => ?_)
  have h := byThree.1
  have three := byThree.2.2.2
  refine Exists.elim (oneHole_axis_increment_two M c hc hδ η hη hr hfit hclear)
    (fun r' byInc => ?_)
  have h' := byInc.1
  have inc := byInc.2.2.2
  refine Exists.elim (oneHole_double_principal M c hc hδ η hη hr hfit hclear)
    (fun F byPrincipal => ?_)
  refine Exists.elim byPrincipal (fun L₀ prices => ?_)
  have principal := prices.2
  let R := min s (min r r')
  have hR := show 0 < R from lt_min hs (lt_min h h')
  have sub : R ≤ s := min_le_left _ _
  have le₁ : R ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have le₂ : R ≤ r' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,hR,sub.trans hsc,sub.trans hso,?_⟩
  intro χ ζ inside supp flat p q m
  obtain ⟨D,cap,axis⟩ := axis_caps χ
  obtain ⟨D',_,outer⟩ := axis_caps ζ
  obtain ⟨C,L₄,hC,gate⟩ := oneHole_lift_power_gate M c hδ η hη r_obs (p+1) q (m+4)
  obtain ⟨B,L₅,_,value⟩ := three (p+1) q (m+1)
  obtain ⟨Y,L₆,_,err⟩ := three (p+1) (q+1) m
  obtain ⟨T,L₇,src⟩ := inc (p+1) q (m+1) D
  let X := oneHoleAxisThreeCost Z D B (|shift|+N) (3*T) C Y
  let J₀ := oneHoleAxisCost Z D B (|shift|+N) (9*T) C Y D' X
  refine ⟨X,Real.sqrt (F^2 * (3*J₀^2)),max L₀ (max L₁ (max L₂ (max L₃
    (max L₄ (max L₅ (max L₆ L₇)))))),?_⟩
  intro l hl hL E S n z a b K L β U rep W
  obtain ⟨l₀,l₁,l₂,l₃,l₄,l₅,l₆,l₇⟩ :=
    (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l ∧ L₄ ≤ l ∧ L₅ ≤ l ∧ L₆ ≤ l ∧ L₇ ≤ l by
      simpa only [max_le_iff] using hL)
  obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
  obtain ⟨Q⟩ := form l hl l₂ E g shift le_rfl
  obtain ⟨v,A,read,act,law⟩ := row R hR sub l hl l₁ E g shift Q
  let I := Q.evaluation.restrictScalars ℝ
  let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs
    ((p+1 : ℕ) : ℝ) ((q+1 : ℕ) : ℝ)) (m+4)).restrictScalars ℝ
  let H := fun v : Q.Carrier => OneHoleLiftTest z a (δ / 4 / (l : ℝ)) (Q.evaluation v)
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₃ E.cell.green_eq g))
  obtain ⟨M₀,compat,sym,range,ims⟩ := gate l hl l₄ E g shift Q
  obtain ⟨V,hv,rv⟩ := value l hl l₅ E
  obtain ⟨y,hy,ry⟩ := err l hl l₆ E
  let f := fun x : Phys => cuspGauge Z x • b (E.chartColumn c x)
  have same := axis_match_on_ball K (energyValue I v) V (f := f) le₁ read rv
  have loss := axis_match_on_ball J (energyValue I v) y (f := f) le₁ read ry
  have eq : W = tagMaskedColumn χ K (energyValue I v) :=
    axis_mask_eq χ K U (energyValue I v) (f := f) inside rep read
  have pay := src l hl l₇ E R t le₂ (energyValue I v) A read act
  have cut : OneHolePhysicalThree (tagMaskedColumn χ K (energyValue I v)) X :=
    oneHole_axis_three_cut I H v A (ball 0 R) Z t law M₀ K J C compat sym ims range
      χ inside cap.cap cap.first V y same loss (axis_forget hv) (axis_forget hy) ht
      (pay χ inside cap.cap).1
  rw [eq]
  refine ⟨cut,?_⟩
  intro P hp u v' i k τ hτ
  refine principal ζ supp J₀ l hl l₀ E (P u v') i k τ hτ ?_
  intro j
  have inAxis : tsupport (⇑(oneHoleCoordCut χ j)) ⊆ ball 0 R := by
    change tsupport ((⇑χ) * (fun x : Phys => x j)) ⊆ ball 0 R
    exact tsupport_mul_subset_left.trans inside
  exact oneHole_axis_paid_coord I Q.evaluation_injective' H v A (ball 0 R) Z t law
    M₀ K J hC compat sym ims range V y same loss hv hy ht χ ζ flat j cap.cap (axis j) (outer j)
    inAxis (pay _ inAxis (axis j).cap).2 cut P hp u v' i k τ hτ

end ThermalCrystals.Ground
