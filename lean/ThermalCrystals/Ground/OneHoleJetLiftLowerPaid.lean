import ThermalCrystals.Ground.OneHoleJetLiftLowerPrice

/-! # Uniform fourth derivatives of the physical signed increment

Combine the eight lower terms with the principal Hessian on its actual
compact representative. The extra plateau drops out before the estimate
is exported. No translation is passed through an angular projection.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Only the fourth derivatives are charged in this predicate. -/
def OneHoleFourthColumns (P : Column n H) (T : ℝ) : Prop :=
  ∃ p : Fin n → Fin n → Column n H,
    OneHoleHessianRows P p ∧ ∀ a b, OneHoleHessian (p a b) T

theorem oneHole_fourth_columns_double {P : Column n H} {T : ℝ}
    (paid : OneHoleFourthColumns P T) (p : Fin n → Fin n → Column n H)
    (hp : OneHoleHessianRows P p) (a b i k : Fin n) (s h : ℝ) :
    ‖oneHoleDouble i k s h (p a b)‖ ≤ T := by
  obtain ⟨q,⟨g,w,d⟩,cap⟩ := paid
  obtain ⟨f,hf,df⟩ := hp
  have same : f a = g a := tendsto_nhds_unique
    (difference_tendsto _ _ hf a) (difference_tendsto _ _ w a)
  have da := df a
  rw [same] at da
  have eq : p a b = q a b := tendsto_nhds_unique
    (difference_tendsto _ _ da b) (difference_tendsto _ _ (d a) b)
  rw [eq]
  exact oneHole_double_le (cap a b) i k s h

end LiftRegularity

private theorem lower_plateau {R : ℝ} (hR : 0 < R) (χ : Cutoff 3)
    (sub : tsupport (⇑χ) ⊆ ball 0 R) :
    ∃ ζ : Cutoff 3, tsupport (⇑ζ) ⊆ ball 0 R ∧ ∀ x ∈ tsupport (⇑χ), ζ x = 1 := by
  obtain ⟨r,⟨hr,lt⟩,inside⟩ := exists_pos_lt_subset_ball hR (isClosed_tsupport _) sub
  let core : ContDiffBump (0 : Phys) := ⟨r,(r+R)/2,hr,by linarith⟩
  refine ⟨⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩,?_,?_⟩
  · change tsupport (⇑core) ⊆ ball (0 : Phys) R
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change (r+R)/2 < R; linarith)
  · exact fun _ hx => (core.eventuallyEq_one_of_mem_ball (inside hx)).eq_of_nhds

private theorem lower_supported {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (χ ζ : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ζ x = 1) (K : H →L[ℝ] H)
    (A : Phys → H →L[ℝ] H) (U P : Column 3 H)
    (read : ∀ᵐ x ∂volume, P x = A x (tagMaskedColumn χ K U x)) :
    cutColumn ζ P = P := by
  apply Lp.ext
  filter_upwards [cutColumn_ae ζ P, read, tagMaskedColumn_ae χ K U] with x out val mask
  rw [out]
  by_cases hx : x ∈ tsupport (⇑χ)
  · rw [flat x hx, one_smul]
  · rw [val, mask, image_eq_zero_of_notMem_tsupport hx, zero_smul, map_zero, smul_zero]

/-- For the U and P of the physical two-step equation, the cost is
8 times the common lower cost plus the principal cost, both pre-cell. -/
theorem oneHole_lower_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧
    ∀ χ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R → ∀ p q m : ℕ,
    ∃ (T : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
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
        ∀ P : Column 3 (ColumnSpace S n),
        (∀ᵐ x ∂volume, P x = oneHoleSignedTagOp L β x (W x)) → OneHoleFourthColumns P T := by
  obtain ⟨R,hR,hRc,hRo,rem⟩ := oneHole_axis_remainder M c hc hδ η hη hr hfit hclear
  obtain ⟨C,L₁,_,factors⟩ := oneHole_lower_factors M c hc hδ η hη hr hfit hclear
  refine ⟨R,hR,hRc,hRo,?_⟩
  intro χ inside p q m
  obtain ⟨ζ,sub,flat⟩ := lower_plateau (by positivity : 0 < r_obs/4) χ
    (inside.trans (ball_subset_ball hRo))
  obtain ⟨D,cap⟩ := oneHole_regular_cut_exists ζ
  obtain ⟨X,T,L₂,paid⟩ := rem χ ζ inside sub flat p q m
  refine ⟨8*(9*(D*C*X))+T,max L₁ L₂,?_⟩
  intro l hl hL E S n z a b K L β U rep W P read
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hL
  obtain ⟨v₀,v₁,v₂⟩ := factors l hl l₁ E
  obtain ⟨cost,g,p',z',w,_,rows,high⟩ := paid l hl l₂ E U rep P read
  have eq : cutColumn ζ P = P := lower_supported χ ζ flat K (oneHoleSignedTagOp L β) U P read
  rw [eq] at rows
  refine ⟨_,rows,?_⟩
  intro u v
  exact oneHole_hessian_add (oneHole_lower_eight L ζ β _ _ v₀ v₁ v₂ sub cap W g cost w u v)
    (high u v).2.1

end ThermalCrystals.Ground
