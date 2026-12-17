import ThermalCrystals.Ground.OneHoleJetLiftIMS
import ThermalCrystals.Ground.PhysicalLiftedCuspLocalData
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS

/-! # Absorption of the gauged drift in the one-hole energy

The regular source is estimated before the drift is added. Each direction
of the drift has coefficient bounded by the cusp rate. Moving the cutoff
inside the gradient produces just a derivative of the cutoff on the value.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem lift_direction_le (i : Fin n) (x : Space n) : |cuspDirection i x| ≤ 1 := by
  change |x i / ‖x‖| ≤ 1
  rw [abs_div, abs_norm]
  by_cases h : x = 0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le x i)

private theorem cut_drift_slot (κ : ℝ) (i : Fin n) (χ : Cutoff n) (K : H →L[ℝ] H)
    (f : Column n H) :
    ‖tagMaskedColumn χ K (jetColumn (fun x => liftDriftComponent κ i x • f x))‖ ≤
      |κ| * ‖tagMaskedColumn χ K f‖ := by
  have eq (x : Space n) : liftDriftComponent κ i x = κ * cuspDirection i x := by
    simp only [liftDriftComponent, cuspDirection, div_eq_mul_inv, mul_comm (‖x‖⁻¹) (x i)]
  let u := fun x : Space n => liftDriftComponent κ i x • f x
  have m : MemLp u 2 volume := by
    simp only [u, eq]
    exact ((cuspDirection_memLp_top i).const_mul κ).smul (r := 2) (Lp.memLp f)
  change ‖tagMaskedColumn χ K (jetColumn u)‖ ≤ _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [tagMaskedColumn_ae χ K (jetColumn u), jetColumn_ae m,
    tagMaskedColumn_ae χ K f] with x a b c
  rw [a, b, c]
  change ‖χ x • K (liftDriftComponent κ i x • f x)‖ ≤ |κ| * ‖χ x • K (f x)‖
  rw [eq, map_smul, smul_comm (χ x) (κ * cuspDirection i x), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_mul _ _).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) (lift_direction_le i x))) (norm_nonneg _)

/-- Estimate the full ambient column using just the projected regular
source, the value and the masked first derivatives on the same cutoff. -/
theorem oneHole_lift_drift_cut (I : F →L[ℝ] H) (κ : ℝ) (S : Column n H)
    (w : energyGraph n I) (K : H →L[ℝ] H) (χ : Cutoff n) :
    let U := fun v : Column n H => cutColumn χ (K.compLpL 2 volume v)
    ‖U (originalDriftForcing I κ (⇑S) w)‖ ≤ ‖U S‖ +
      (∑ i, |κ| * ‖U (energyGradient I i w)‖) + (κ^2/2) * ‖U (energyValue I w)‖ := by
  intro U
  let M := tagMaskedColumn χ K
  have coe : jetColumn (⇑S) = S := by simp [jetColumn, Lp.memLp]
  change ‖M (originalDriftForcing I κ (⇑S) w)‖ ≤ ‖M S‖ +
    (∑ i, |κ| * ‖M (energyGradient I i w)‖) + (κ^2/2) * ‖M (energyValue I w)‖
  simp only [originalDriftForcing, coe, map_add, map_smul, map_sum]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => cut_drift_slot κ i χ K (energyGradient I i w))
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ κ^2/2)]

/-- Undo the derivative of a cutoff with only the mass of the derivative
cutoff. This also applies to a wider auxiliary energy. -/
theorem oneHole_lift_cut_gradient (I : F →L[ℝ] H) (w : energyGraph n I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (χ : Cutoff n) (i : Fin n) :
    ‖cutColumn χ (K.compLpL 2 volume (energyGradient I i w))‖ ≤
      Real.sqrt 2 * ‖cutEnergy I χ (transverseMask I A K compat w)‖ +
      ‖cutColumn (cutDeriv i χ) (K.compLpL 2 volume (energyValue I w))‖ := by
  let u := cutEnergy I χ (transverseMask I A K compat w)
  let m := cutColumn (cutDeriv i χ) (K.compLpL 2 volume (energyValue I w))
  have eq : cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) =
      energyGradient I i u - m := by
    dsimp only [u,m]
    rw [cutEnergy_gradient, transverseMask_gradient, transverseMask_value, add_sub_cancel_left]
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add
    (((energyGradient I i).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (energyGradient_norm_le I i) (norm_nonneg _))) le_rfl)

/-- The fixed cost used at any degree. The term linear in the unknown
energy is absorbed by the square of its coefficient. -/
def oneHoleDriftBudget (n : ℕ) (κ B : ℝ) : ℝ :=
  Real.sqrt (2 * ((B + n * (|κ| * B) + (κ^2/2) * B) * B +
    (1/2 : ℝ) * (n * B^2) + B^2) + (n * |κ| * Real.sqrt 2 * B)^2)

/-- The base energy and the gradient needed in the next IMS error depend
only on the pre-cell mass and forcing bounds. No field derivative appears. -/
theorem oneHole_lift_absorb_drift (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph n I) (κ : ℝ) (S : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
      EnergyEquationAt I w θ (originalDriftForcing I κ (⇑S) w) 0)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖E (I v)‖ ^ 2)
    (range : ∀ f, D (A (A f))) (χ : Cutoff n) (inside : tsupport (⇑χ) ⊆ U)
    {B : ℝ} (src : ‖cutColumn χ (K.compLpL 2 volume S)‖ ≤ B)
    (val : ‖cutColumn χ (K.compLpL 2 volume (energyValue I w))‖ ≤ B)
    (der : ∀ i, ‖cutColumn (cutDeriv i χ) (K.compLpL 2 volume (energyValue I w))‖ ≤ B)
    (err : ‖cutColumn χ (E.compLpL 2 volume (energyValue I w))‖ ≤ B) :
    ‖cutEnergy I χ (transverseMask I A K compat w)‖ ≤ oneHoleDriftBudget n κ B ∧
    (∀ i, ‖cutColumn χ (K.compLpL 2 volume (energyGradient I i w))‖ ≤
      Real.sqrt 2 * oneHoleDriftBudget n κ B + B) ∧
    ‖cutColumn χ (K.compLpL 2 volume (originalDriftForcing I κ (⇑S) w))‖ ≤
      B + n * (|κ| * (Real.sqrt 2 * oneHoleDriftBudget n κ B + B)) + (κ^2/2) * B := by
  let t := ‖cutEnergy I χ (transverseMask I A K compat w)‖
  have hB := (norm_nonneg _).trans src
  have grad (i : Fin n) : ‖cutColumn χ (K.compLpL 2 volume (energyGradient I i w))‖ ≤
      Real.sqrt 2 * t + B :=
    (oneHole_lift_cut_gradient I w A K compat χ i).trans (add_le_add le_rfl (der i))
  have force : ‖cutColumn χ (K.compLpL 2 volume (originalDriftForcing I κ (⇑S) w))‖ ≤
      B + n * (|κ| * (Real.sqrt 2 * t + B)) + (κ^2/2) * B := by
    refine (oneHole_lift_drift_cut I κ S w K χ).trans
      (add_le_add (add_le_add src ?_) (mul_le_mul_of_nonneg_left val (by positivity)))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (grad i) (abs_nonneg κ))
  have dsum : (∑ i, ‖cutColumn (cutDeriv i χ)
      (K.compLpL 2 volume (energyValue I w))‖ ^ 2) ≤ (n : ℝ) * B^2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (der i) 2)
  have raw := oneHole_lift_base_energy I D w _ U base A K E compat sym ims range χ inside
  have quad : t^2 ≤ (B + n * (|κ| * (Real.sqrt 2 * t + B)) + (κ^2/2) * B) * B +
      (1/2 : ℝ) * (n * B^2) + B^2 :=
    raw.trans (add_le_add (add_le_add
      (mul_le_mul force val (norm_nonneg _) ((norm_nonneg _).trans force))
      (mul_le_mul_of_nonneg_left dsum (by norm_num)))
      (pow_le_pow_left₀ (norm_nonneg _) err 2))
  have bound : t ≤ oneHoleDriftBudget n κ B := by
    unfold oneHoleDriftBudget
    apply Real.le_sqrt_of_sq_le
    nlinarith only [quad, sq_nonneg (t - (n : ℝ) * |κ| * Real.sqrt 2 * B)]
  have step := add_le_add (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg 2)) (le_refl B)
  refine ⟨bound, fun i => (grad i).trans step, force.trans ?_⟩
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left step (abs_nonneg _)) (Nat.cast_nonneg n))) le_rfl

end ThermalCrystals.Ground.LiftRegularity
