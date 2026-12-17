import ThermalCrystals.Ground.OneHoleJetLiftCoordinateRows
import ThermalCrystals.Ground.OneHoleJetTailBase

/-! # The principal signed kinetic difference before and after a bounded test

The coefficient vanishes at the fixed centre. Sum the squares of the
three coordinate estimates before taking the square root. No derivative
of a quotient by the radius is needed.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cutProduct cutProduct_ae
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
open private reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Use the zero at the centre directly on the kinetic difference. -/
theorem oneHole_coord_square (χ : Cutoff 3) (f v : Column 3 H) {A T : ℝ}
    (val : ∀ᵐ x ∂volume, ‖f x‖ ≤ |χ x| * (A * ‖x‖ * ‖v x‖))
    (paid : ∀ j, ‖cutColumn (oneHoleCoordCut χ j) v‖ ≤ T) :
    ‖f‖ ≤ Real.sqrt (A^2 * (3*T^2)) := by
  let w := fun j => cutColumn (oneHoleCoordCut χ j) v
  have intg (j : Fin 3) : Integrable (fun x => ‖w j x‖^2) volume :=
    (Lp.memLp (w j)).integrable_norm_pow (by norm_num)
  have eq (j : Fin 3) : ∀ᵐ x ∂volume, w j x = (χ x * x j) • v x :=
    cutColumn_ae (oneHoleCoordCut χ j) v
  have sum : (∑ j, ‖w j‖^2) ≤ 3*T^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (paid j) 2)
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sum (sq_nonneg _))
  simp only [← integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum _ (fun j _ => intg j),← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ (fun j _ => intg j)).const_mul _) ?_
  filter_upwards [val,ae_all_iff.mpr eq] with x a e
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  have radial : ‖x‖^2 = ∑ j : Fin 3, (x j)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,sq_abs]
  simp only [e,norm_smul,Real.norm_eq_abs,sq_abs,mul_pow,radial,
    ← Finset.sum_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

end LiftRegularity

/-- The weighted representative V is at p+1 and m+4. The reciprocal
gate L restores p and m+5 on the original quarter-width row. The
Laplacian u of V is the same for every direction and step. -/
theorem oneHole_signed_kinetic_difference {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧ ∀ χ : Cutoff 3,
      tsupport (⇑χ) ⊆ ball 0 R → ∀ p q m : ℕ,
      ∃ (B T U : ℝ) (L₀ : ℕ), 0 ≤ U ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let a := δ / 2 / (l : ℝ)
        let W := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
        let K := (oneHoleLiftGateMap S z a W (m+4)).restrictScalars ℝ
        let L := (gateCLM S n (oneHoleSmoothRep z a n *
          E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ V u : Column 3 (ColumnSpace S n), OneHoleCoordRows χ V u B T ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (b (E.chartColumn c x))) ∧
          ∀ (k : Fin 3) (h : ℝ), ∃ f : Column 3 (ColumnSpace S n), ‖f‖ ≤ U ∧
            ∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (E.oneHoleIncrementRep η hη c x)
              (difference (EuclideanSpace.single k 1) h u x))) := by
  obtain ⟨R,hR,hRc,hRo,rows⟩ := oneHole_coord_physical M c hc hδ η hη hr hfit hclear
  obtain ⟨A,L₁,hA,val⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  refine ⟨R,hR,hRc,hRo,?_⟩
  intro χ sub p q m
  obtain ⟨B,T,L₂,paid⟩ := rows χ sub (p+1) q m
  refine ⟨B,T,Real.sqrt (A^2*(3*T^2)),max L₁ L₂,Real.sqrt_nonneg _,?_⟩
  intro l hl hL E S n z a W K L b
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hL
  obtain ⟨V,u,hv,rep⟩ := paid l hl l₂ E
  refine ⟨V,u,hv,rep,?_⟩
  intro k h
  obtain ⟨_,_,_,_,_,_,_,_,diff⟩ := hv
  let v := difference (EuclideanSpace.single k (1:ℝ)) h u
  let β := E.oneHoleIncrementRep η hη c
  let f := cutProduct L χ β v
  have eq : ∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (v x))) := by
    filter_upwards [cutProduct_ae L χ β (E.continuous_oneHoleIncrementRep η hη c) v] with x e
    unfold f
    rw [e,columnMult_smul_rep,map_smul]
  refine ⟨f,oneHole_coord_square χ f v ?_ (fun j => diff j k h),eq⟩
  filter_upwards [eq] with x e
  rw [e,norm_neg,norm_smul,Real.norm_eq_abs]
  by_cases hx : x ∈ ball (0 : Phys) R
  · exact mul_le_mul_of_nonneg_left
      (reciprocal_bound E η hη c r_obs z a (β x) (mul_nonneg hA (norm_nonneg x))
        (fun y hy => val l hl l₁ E y hy x ((mem_ball_zero_iff.mp hx).trans_le hRo)) (v x))
      (abs_nonneg _)
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun e => hx (sub e))
    rw [hz,abs_zero,zero_mul,zero_mul]

namespace LiftRegularity

variable {n : ℕ} {F H W : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

end LiftRegularity
end ThermalCrystals.Ground
