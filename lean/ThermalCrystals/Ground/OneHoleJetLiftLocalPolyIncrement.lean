import ThermalCrystals.Ground.OneHoleJetLiftLocalPolyMode
import ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorSymbol
import ThermalCrystals.Ground.OneHoleJetLiftLocalSevenStep
import ThermalCrystals.Ground.OneHoleJetLiftTagRegauge
import ThermalCrystals.Ground.OneHoleJetLiftKinetic

/-! # From Cartesian polynomial rows to the tested increment

The operator and the physical column share a single fixed pad. On
the tested ball both pad factors are one. Every Taylor layer uses the
same column with one additional field weight and one fewer gate.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private reciprocal_action from ThermalCrystals.Ground.OneHoleJetLiftKinetic
open private tag_signed_table from ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorSymbol
attribute [local instance] InnerProductSpace.complexToReal

/-- Physical estimates, as one statement. At s=7, j=3, e=m+5 the
column has gate m+8. Only the fourth coordinate product is needed
without projecting away modes below d. -/
def OneHolePolyAt {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ Z R r_obs : ℝ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (d s j p q e : ℕ) : Prop :=
    ∃ τ : Cutoff 3, tsupport (⇑τ) ⊆ ball 0 (r_obs/4) ∧
      (∀ x ∈ ball (0 : Phys) R, τ x = 1) ∧
      ∃ (T : ℝ) (L₀ : ℕ), 0 ≤ T ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
        ∀ E : GroundCell M l hl,
          let S := Λ.supercell l hl
          let n := spectators M l
          let z := cellPoint S c
          let V := fun x => cuspGauge Z x •
            oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)
          let Y := E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) q
          let U := oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) Y (e+3)
          ∃ u : Column 3 (ColumnSpace S n), (∀ᵐ x ∂volume, u x = τ x • U (V x)) ∧
            ∀ i : Fin 3, ∃ X : Column 3 (ColumnSpace S n),
              (∀ᵐ x ∂volume, X x = x i • u x) ∧ OneHolePolyRows d s T j X

/-- The number of Taylor steps is independent of the degree and of
the derivative order. No additional field power occurs in this transfer. -/
theorem oneHole_poly_increment {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ R : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (hR : 0 < R) (d s j p q e : ℕ) (hs : s ≤ d+2)
    (physical : OneHolePolyAt M c δ Z R r_obs η hη d s j p q e) :
    OneHoleIncrementAt M c δ Z R r_obs η hη d s p q (e+4) := by
  by_contra hne1
  obtain ⟨τ,supp,flat,T,L₁,hT,col⟩ := physical
  obtain ⟨D,L₂,hD,table⟩ := tag_signed_table M c hc hδ η hη hr hfit hclear (s+j+1) τ supp
  apply hne1
  have cost := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (oneHole_poly_cost_nonneg d s j T hD)
  have sign : oneHoleCuspRate Z d - Z ≤ 0 := sub_nonpos.mpr
    (div_le_self hc.charge_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg d)))
  by_contra hne2
  obtain ⟨C,hC,gauge⟩ := oneHole_regauge_budget (2*d+3) s (by omega) (by omega) sign cost
  apply hne2
  refine ⟨C,max L₁ L₂,hC,?_⟩
  intro l hl hL E g shift Q S z I W K t a χ w F mode
  by_contra hne3
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hL
  apply hne3
  let n := spectators M l
  let v := δ / 2 / (l : ℝ)
  let V := fun x => cuspGauge Z x • oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)
  let β := E.oneHoleIncrementRep η hη c
  by_contra hne4
  obtain ⟨u,rep,rows⟩ := col l hl l₁ E
  obtain ⟨G,coeff,zero,readG⟩ := table l hl l₂ E
  apply hne4
  let P := oneHoleMatrixColumn (G []) u
  have paid := oneHole_poly_mode d s j a hD hT G coeff zero u rows
  have repP : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) R →
      P x = -K (columnMult S (β x) (V x)) := by
    filter_upwards [rep,oneHole_matrix_column_read coeff u] with x r b hx
    unfold P
    rw [b]
    refine (readG x _).trans ?_
    rw [r,flat x hx,one_smul,one_smul]
    exact congrArg Neg.neg (reciprocal_action E η hη c r_obs z v p q e (β x) (V x))
  by_contra hne5
  obtain ⟨J₀,jet₀,nil,cap⟩ := oneHole_mode_order_jet s _ paid
  obtain ⟨J,jet,root,cost⟩ := gauge (ColumnSpace S n) J₀ jet₀ cap
  apply hne5
  refine ⟨J,jet,cost,?_⟩
  intro φ inside
  have eq := oneHole_gauged_increment_projection mode hR K P
    repP φ inside
  rw [eq]
  let u := jetColumn (normalizedRealMode d a P)
  let κ := oneHoleCuspRate Z d - Z
  apply Lp.ext
  filter_upwards [cutColumn_ae φ (cuspSourceColumn κ χ u),cutColumn_ae φ (jetColumn (J [])),
    cuspSourceColumn_plateau κ χ u (tsupport (⇑φ)) (fun x hx => mode.plateau x (inside hx)),
    jetColumn_ae (jet.memLp [] (by simp))] with X e b read val
  change cutColumn φ (cuspSourceColumn κ χ u) X = _
  rw [e,b,val,root,nil]
  by_cases hx : X ∈ tsupport (⇑φ)
  · rw [read hx]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact (zero_smul _ _).trans (zero_smul _ _).symm

end ThermalCrystals.Ground
