import ThermalCrystals.Ground.OneHoleJetLiftBudget
import ThermalCrystals.Ground.PhysicalJointCutNorm

/-! # The original tag kinetic estimate before angular projection

Use the matched real tensor law of the three-dimensional row, keeping the
original kinetic coefficient. Apply Hardy to the *same* cutoff and gate as
the squared test. Its derivative is exactly a gradient of the cut energy
vector. The resulting term is linear in the unknown graph norm.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private readKinetic from ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem tag_tensor_law (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (u : Column 3 F) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun i => du i))
    (G : Column 3 H) (R : ℝ)
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ a, D a → inner ℝ (∫ x, φ x • u x) a +
        (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I a) =
        inner ℝ (∫ x, φ x • G x) (I a)) :
    let w := energyOf I u du weak
    ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0 := by
  intro w
  have read (i : Fin 3) : energyGradient I i w = du i := gradient_rowsOf _ _ _
  refine energy_equation_of_tensor_tests I inj D w G 0 (ball 0 R) isOpen_ball ?_
  intro φ sm cp sub a ha
  have eq := law φ sm cp sub a ha
  rw [readKinetic φ sm cp du (I a)] at eq
  have zero : (∫ x, φ x • (0 : Column 3 F) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero F 2 volume] with x e
    simp [e]
  simp only [read,zero,inner_zero_left,add_zero]
  exact eq

-- Use the complex L² norm identity here, before specializing to a graph.
-- The masked Hardy estimate puts K outside the cutoff on both sides.
private theorem tag_pole_sq (Z : ℝ) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) (χ : Cutoff 3) (K : H →L[ℝ] H) :
    ‖tagMaskedColumn χ K (parentPrimaryPole Z u)‖ ^ 2 ≤
      4 * Z^2 * ∑ j, ‖K.compLpL 2 volume
        (cutColumn (cutDeriv j χ) u + cutColumn χ (g j))‖ ^ 2 := by
  let src := K.compLpL 2 volume (cutColumn χ (parentPrimaryPole Z u))
  let dy := fun j => K.compLpL 2 volume (cutColumn (cutDeriv j χ) u + cutColumn χ (g j))
  have read : src = tagMaskedColumn χ K (parentPrimaryPole Z u) :=
    cutColumn_compLp K χ (parentPrimaryPole Z u)
  have raw : (∫ x, ‖src x‖ ^ 2) ≤ 4 * Z^2 * ∑ j, ∫ x, ‖dy j x‖ ^ 2 :=
    parentPrimaryPole_masked_cost Z u g weak χ K
  have total : (∑ j, ∫ x, ‖dy j x‖ ^ 2) = ∑ j, ‖dy j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => integral_norm_sq_eq_norm_sq (dy j)
  have sq : (∫ x, ‖src x‖ ^ 2) = ‖tagMaskedColumn χ K (parentPrimaryPole Z u)‖ ^ 2 :=
    (integral_norm_sq_eq_norm_sq src).trans (congrArg (fun v : Column 3 H => ‖v‖ ^ 2) read)
  exact sq.symm.trans_le (raw.trans_eq (congrArg (fun t : ℝ => 4 * Z^2 * t) total))

private theorem tag_pole_scalar (Z t : ℝ) :
    4 * Z^2 * (3 * (Real.sqrt 2 * t)^2) ≤ (6 * |Z| * t)^2 := by
  rw [mul_pow,Real.sq_sqrt (by norm_num),mul_pow,mul_pow,sq_abs]
  nlinarith only [mul_nonneg (sq_nonneg Z) (sq_nonneg t)]

private theorem pole_cost (I : F →L[ℝ] H) (w : energyGraph 3 I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (Z : ℝ) (χ : Cutoff 3) :
    ‖tagMaskedColumn χ K (parentPrimaryPole Z (energyValue I w))‖ ≤
      6 * |Z| * ‖cutEnergy I χ (transverseMask I A K compat w)‖ := by
  let v := cutEnergy I χ (transverseMask I A K compat w)
  have row (j : Fin 3) : K.compLpL 2 volume
      (cutColumn (cutDeriv j χ) (energyValue I w) + cutColumn χ (energyGradient I j w)) =
      energyGradient I j v := by
    dsimp only [v]
    rw [map_add,cutColumn_compLp,cutColumn_compLp,cutEnergy_gradient,
      transverseMask_gradient,transverseMask_value]
  have grad (j : Fin 3) : ‖energyGradient I j v‖ ≤ Real.sqrt 2 * ‖v‖ :=
    ((energyGradient I j).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (energyGradient_norm_le I j) (norm_nonneg _))
  have cap : (∑ i, ‖K.compLpL 2 volume (cutColumn (cutDeriv i χ) (energyValue I w) +
      cutColumn χ (energyGradient I i w))‖ ^ 2) ≤ 3 * (Real.sqrt 2 * ‖v‖)^2 := by
    refine le_trans (b := ∑ _i : Fin 3, (Real.sqrt 2 * ‖v‖)^2) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (row i)).trans_le (grad i)) 2
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, le_refl]
  have raw := tag_pole_sq Z (energyValue I w) (fun j => energyGradient I j w)
    (energyValue_gradient I w) χ K
  exact le_of_sq_le_sq
    ((raw.trans (mul_le_mul_of_nonneg_left cap (by positivity))).trans (tag_pole_scalar Z ‖v‖))
    (by positivity)

/-- Physical three-dimensional kinetic cost. The only mass inputs are the
regular source, the value, its cutoff losses, and the spectator IMS loss. -/
theorem oneHole_tag_cut_kinetic (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (u : Column 3 F) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun i => du i))
    (Z : ℝ) (f : Column 3 H) (R : ℝ)
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ a, D a → inner ℝ (∫ x, φ x • u x) a +
        (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I a) =
        inner ℝ (∫ x, φ x • (parentPrimaryPole Z (I.compLpL 2 volume u) + f) x) (I a))
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖J (I v)‖ ^ 2)
    (range : ∀ v, D (A (A v))) (χ : Cutoff 3) (inside : tsupport (⇑χ) ⊆ ball 0 R)
    {B : ℝ} (src : ‖tagMaskedColumn χ K f‖ ≤ B)
    (val : ‖tagMaskedColumn χ K (I.compLpL 2 volume u)‖ ≤ B)
    (der : ∀ i, ‖tagMaskedColumn (cutDeriv i χ) K (I.compLpL 2 volume u)‖ ≤ B)
    (err : ‖tagMaskedColumn χ J (I.compLpL 2 volume u)‖ ≤ B) :
    ∀ i, ‖tagMaskedColumn χ K (du i)‖ ≤
      Real.sqrt 2 * Real.sqrt (7*B^2 + (6 * |Z| * B)^2) + B := by
  let w := energyOf I u du weak
  let G := parentPrimaryPole Z (energyValue I w) + f
  let t := ‖cutEnergy I χ (transverseMask I A K compat w)‖
  have raw := oneHole_lift_base_energy I D w G (ball 0 R)
    (tag_tensor_law I inj D u du weak G R law) A K J compat sym ims range χ inside
  have force : ‖tagMaskedColumn χ K G‖ ≤ 6 * |Z| * t + B := by
    unfold G
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (pole_cost I w A K compat Z χ) src)
  have loss : (∑ i, ‖tagMaskedColumn (cutDeriv i χ) K (I.compLpL 2 volume u)‖^2) ≤ 3 * B^2 := by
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
  intro i
  have grad : energyGradient I i w = du i := gradient_rowsOf _ _ _
  rw [← grad]
  exact (oneHole_lift_cut_gradient I w A K compat χ i).trans
    (add_le_add (mul_le_mul_of_nonneg_left cap (Real.sqrt_nonneg _)) (der i))

end LiftRegularity
end ThermalCrystals.Ground
