import ThermalCrystals.Ground.OneHoleJetLiftDoubleHessian
import ThermalCrystals.Ground.OneHoleJetLiftDoubleCut
import ThermalCrystals.Ground.OneHoleJetLiftCoordinatePair
import ThermalCrystals.Ground.OneHoleJetLiftFifthRow

/-! # The vanishing physical product and the exact lifted test

The physical principal term is charged only against coordinate-weighted
second differences. On the lift the controlling expression is the signed
contraction of the second difference of the combined Hessian. These
identities do not identify physical translations with lifted ones.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cutProduct cutProduct_ae
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
open private reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic
attribute [local instance] InnerProductSpace.complexToReal

/-- The centre zero and reciprocal field pay precisely the undifferentiated
coefficient on the outermost physical difference. The three input costs
can be obtained from oneHole_double_coord with φ = ζ xⱼ. -/
theorem oneHole_double_principal {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (A : ℝ) (L₀ : ℕ), 0 ≤ A ∧ ∀ (ζ : Cutoff 3), tsupport (⇑ζ) ⊆ ball 0 (r_obs/4) →
    ∀ (B : ℝ) (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let s := δ / 2 / (l : ℝ)
      let L := (gateCLM S n (oneHoleSmoothRep z s n *
        E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
      let β := E.oneHoleIncrementRep η hη c
      ∀ (p : Column 3 (ColumnSpace S n)) (i k : Fin 3) (t h : ℝ),
        let w := oneHoleDouble i k t h p
        (∀ j, ‖cutColumn (oneHoleCoordCut ζ j) w‖ ≤ B) →
        ∃ f : Column 3 (ColumnSpace S n), ‖f‖ ≤ Real.sqrt (A^2 * (3*B^2)) ∧
          ∀ᵐ x ∂volume, f x = oneHoleSignedCompactOp L ζ β x (w x) := by
  obtain ⟨A,L₀,hA,val⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  refine ⟨A,L₀,hA,?_⟩
  intro ζ sub B l hl hL E S n z s L β p i k t h w axes
  let f := cutProduct L ζ β w
  have eq : ∀ᵐ x ∂volume, f x = -(ζ x • L (columnMult S (β x) (w x))) := by
    filter_upwards [cutProduct_ae L ζ β (E.continuous_oneHoleIncrementRep η hη c) w] with x e
    unfold f
    rw [e,columnMult_smul_rep,map_smul]
  refine ⟨f,oneHole_coord_square ζ f w ?_ axes,?_⟩
  · filter_upwards [eq] with x e
    rw [e,norm_neg,norm_smul,Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (⇑ζ)
    · exact mul_le_mul_of_nonneg_left
        (reciprocal_bound E η hη c r_obs z s (β x) (mul_nonneg hA (norm_nonneg x))
          (fun y hy => val l hl hL E y hy x (mem_ball_zero_iff.mp (sub hx))) (w x))
        (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero,zero_mul,zero_mul]
  · filter_upwards [eq] with x e
    rw [e]
    change -(ζ x • L (columnMult S (β x) (w x))) = ζ x • -L (gateCLM S n (β x) (w x))
    rw [gateCLM_apply,smul_neg]

namespace LiftRegularity
variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact equivalence, including the order of the two small steps.
The regular Hessian stays inside the signed pairing. -/
theorem oneHole_fifth_signed_double (I : F →L[ℝ] H) (v : energyGraph n I) (p r : Column n H)
    (c i k : Fin n) (X : ℝ) :
    OneHoleFifthSignedTest I v p r c i k X ↔
      ∃ᶠ h : ℝ in 𝓝[≠] 0,
        let θ := energyDifference I (EuclideanSpace.single k 1) h v
        ∃ᶠ t : ℝ in 𝓝[≠] 0, -inner ℝ (oneHoleDouble c k t h (p+r)) (energyGradient I i θ) ≤
          (1/2:ℝ) * ‖θ‖^2 + X := by
  rw [oneHole_fifth_signed_test_iff]
  simp only [OneHoleFifthPairCap,oneHoleDouble,difference_adjoint,neg_neg]

/-- A sufficient norm payment. The exact signed test above permits a
smaller payment if drift and increment cancel. -/
theorem oneHole_fifth_signed_of_double (I : F →L[ℝ] H) (v : energyGraph n I)
    (p r : Column n H) (c i k : Fin n) {T : ℝ}
    (pay : ∃ᶠ h : ℝ in 𝓝[≠] 0, ∃ᶠ t : ℝ in 𝓝[≠] 0,
      ‖oneHoleDouble c k t h (p+r)‖ ≤ T) :
    OneHoleFifthSignedTest I v p r c i k (T^2) := by
  rw [oneHole_fifth_signed_double]
  refine pay.mono ?_
  intro h low θ
  refine low.mono ?_
  intro t cap
  have grad := ((energyGradient I i).le_opNorm θ).trans
    (mul_le_mul_of_nonneg_right (energyGradient_norm_le I i) (norm_nonneg _))
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul cap grad (norm_nonneg _) ((norm_nonneg _).trans cap)).trans ?_))
  have sq := sq_nonneg (‖θ‖ - Real.sqrt 2*T)
  rw [sub_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at sq
  linarith only [sq]

end LiftRegularity
end ThermalCrystals.Ground
