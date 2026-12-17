import ThermalCrystals.Ground.OneHoleJetLiftSignedKinetic
import ThermalCrystals.Ground.OneHoleJetLiftTag

/-! # Hardy payment using only the surviving kinetic term -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open PhysicalBoundary Transport GateKinetic ColumnEngine
open private tag_tensor_law tag_pole_sq from ThermalCrystals.Ground.OneHoleJetLiftTag
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem signed_pole_young {r Z d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (pay : r^2 ≤ 4*Z^2*d) : r*b ≤ d/4 + 4*Z^2*b^2 := by
  have le : r ≤ 2 * |Z| * Real.sqrt d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt hd]
    linarith only [pay]
  have sq := sq_nonneg (Real.sqrt d - 4 * |Z| * b)
  rw [sub_sq,Real.sq_sqrt hd,mul_pow,mul_pow,sq_abs] at sq
  linarith only [sq,mul_le_mul_of_nonneg_right le hb]

private theorem signed_hardy_total {d r b C Z loss ims B : ℝ}
    (hC : 0 ≤ C) (test : (1/2:ℝ)*d ≤ r + C*b^2 + (1/2:ℝ)*loss + ims)
    (pole : r ≤ d/4 + 4*Z^2*b^2) (cut : loss ≤ 3*B^2) (err : ims ≤ B^2)
    (mass : b^2 ≤ B^2) : d ≤ (4*C + 16*Z^2 + 10)*B^2 := by
  linarith only [test, pole, cut, err, mul_le_mul_of_nonneg_left mass
    (show 0 ≤ C + 4*Z^2 by positivity)]

-- Separate the product rule from the energy graph. The two cut columns
-- commute with K individually, with no subtraction under compLpL.
private theorem signed_cut_unmask {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (K : Y →L[ℝ] Y) (ψ χ : Cutoff 3) (p q v : Column 3 Y)
    (row : K.compLpL 2 volume (cutColumn ψ p + cutColumn χ q) = v) :
    tagMaskedColumn χ K q = v - tagMaskedColumn ψ K p := by
  have split : K.compLpL 2 volume (cutColumn ψ p + cutColumn χ q) =
      K.compLpL 2 volume (cutColumn ψ p) + K.compLpL 2 volume (cutColumn χ q) :=
    map_add (K.compLpL 2 (volume : Measure (Space 3))) (cutColumn ψ p) (cutColumn χ q)
  have left : K.compLpL 2 volume (cutColumn ψ p) = tagMaskedColumn ψ K p :=
    cutColumn_compLp K ψ p
  have right : K.compLpL 2 volume (cutColumn χ q) = tagMaskedColumn χ K q :=
    cutColumn_compLp K χ q
  have sum : tagMaskedColumn ψ K p + tagMaskedColumn χ K q = v :=
    (congrArg₂ (· + ·) left right).symm.trans (split.symm.trans row)
  exact eq_sub_of_add_eq' sum

-- Identify the three Hardy rows without choosing a complex column instance.
private theorem signed_hardy_graph {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (I : F →L[ℝ] Y) (w : energyGraph 3 I) (A : F →L[ℝ] F)
    (K J : Y →L[ℝ] Y) (compat : I.comp A = K.comp I) (χ : Cutoff 3)
    (src : Column 3 Y) (Z : ℝ) {C B : ℝ} (hC : 0 ≤ C)
    (val : ‖tagMaskedColumn χ K (energyValue I w)‖ ≤ B)
    (der : ∀ i, ‖tagMaskedColumn (cutDeriv i χ) K (energyValue I w)‖ ≤ B)
    (err : ‖tagMaskedColumn χ J (energyValue I w)‖ ≤ B)
    (raw : ‖tagMaskedColumn χ K src‖ ^ 2 ≤ 4 * Z^2 * ∑ j, ‖K.compLpL 2 volume
      (cutColumn (cutDeriv j χ) (energyValue I w) + cutColumn χ (energyGradient I j w))‖ ^ 2)
    (test :
      let v := cutEnergy I χ (transverseMask I A K compat w)
      let V := K.compLpL 2 volume (energyValue I w)
      (1/2:ℝ) * (∑ i, ‖energyGradient I i v‖^2) ≤
        inner ℝ (cutColumn χ (K.compLpL 2 volume src)) (cutColumn χ V) +
          C * ‖cutColumn χ V‖^2 + (1/2:ℝ) * (∑ j, ‖cutColumn (cutDeriv j χ) V‖^2) +
          ‖cutColumn χ (J.compLpL 2 volume (energyValue I w))‖^2) :
    ∀ i, ‖tagMaskedColumn χ K (energyGradient I i w)‖ ≤
      Real.sqrt ((4*C + 16*Z^2 + 10)*B^2) + B := by
  let v := cutEnergy I χ (transverseMask I A K compat w)
  let P := energyValue I w
  let d := ∑ j, ‖energyGradient I j v‖^2
  have row (j : Fin 3) : K.compLpL 2 volume
      (cutColumn (cutDeriv j χ) P + cutColumn χ (energyGradient I j w)) = energyGradient I j v := by
    dsimp only [P, v]
    rw [map_add, cutColumn_compLp, cutColumn_compLp, cutEnergy_gradient,
      transverseMask_gradient, transverseMask_value]
  have paid : ‖tagMaskedColumn χ K src‖^2 ≤ 4 * Z^2 * d := by
    refine raw.trans_eq (congrArg (fun t : ℝ => 4 * Z^2 * t) ?_)
    exact Finset.sum_congr rfl fun j _ => congrArg (fun f : Column 3 Y => ‖f‖^2) (row j)
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have pole := (real_inner_le_norm (tagMaskedColumn χ K src) (tagMaskedColumn χ K P)).trans
    (signed_pole_young hd (norm_nonneg _) paid)
  have cut : (∑ j, ‖tagMaskedColumn (cutDeriv j χ) K P‖^2) ≤ 3*B^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (der i) 2)
  have total : d ≤ (4*C + 16*Z^2 + 10)*B^2 :=
    signed_hardy_total (d := d) (Z := Z) (B := B) hC test pole cut
      (pow_le_pow_left₀ (norm_nonneg _) err 2) (pow_le_pow_left₀ (norm_nonneg _) val 2)
  intro i
  have grad : ‖energyGradient I i v‖^2 ≤ d :=
    Finset.single_le_sum (f := fun j => ‖energyGradient I j v‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have eq : tagMaskedColumn χ K (energyGradient I i w) =
      energyGradient I i v - tagMaskedColumn (cutDeriv i χ) K P :=
    signed_cut_unmask K (cutDeriv i χ) χ P (energyGradient I i w) (energyGradient I i v) (row i)
  exact (congrArg norm eq).trans_le ((norm_sub_le _ _).trans
    (add_le_add (Real.le_sqrt_of_sq_le (grad.trans total)) (der i)))

/-- Only the signed form bound is used for f. In particular there is
no L² cost for the field times the top weighted column. -/
theorem oneHole_tag_signed_hardy (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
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
    {C B : ℝ} (hC : 0 ≤ C)
    (signed : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) R →
      inner ℝ (K (f x)) (K (I (u x))) ≤ ‖A (u x)‖^2 + C * ‖K (I (u x))‖^2)
    (val : ‖tagMaskedColumn χ K (I.compLpL 2 volume u)‖ ≤ B)
    (der : ∀ i, ‖tagMaskedColumn (cutDeriv i χ) K (I.compLpL 2 volume u)‖ ≤ B)
    (err : ‖tagMaskedColumn χ J (I.compLpL 2 volume u)‖ ≤ B) :
    ∀ i, ‖tagMaskedColumn χ K (du i)‖ ≤ Real.sqrt ((4*C + 16*Z^2 + 10)*B^2) + B := by
  let w := energyOf I u du weak
  let P := energyValue I w
  let G := parentPrimaryPole Z P + f
  have cap : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) R →
      inner ℝ (K (f x)) (K (P x)) ≤ ‖A (u x)‖^2 + C * ‖K (P x)‖^2 := by
    filter_upwards [signed,I.coeFn_compLpL u] with x s e hx
    change P x = I (u x) at e
    rw [e]
    exact s hx
  have test := oneHole_lift_signed_kinetic I D w G f (ball 0 R)
    (tag_tensor_law I inj D u du weak G R law) A K J compat sym ims range χ inside C cap
  have sub : G-f = parentPrimaryPole Z P := add_sub_cancel_right _ _
  dsimp only at test
  rw [sub] at test
  have raw := tag_pole_sq Z (energyValue I w) (fun j => energyGradient I j w)
    (energyValue_gradient I w) χ K
  have bound := signed_hardy_graph I w A K J compat χ (parentPrimaryPole Z P)
    Z hC val der err raw test
  intro i
  have read : energyGradient I i w = du i := gradient_rowsOf _ _ _
  exact (congrArg (fun y : Column 3 H => ‖tagMaskedColumn χ K y‖) read.symm).trans_le (bound i)

end ThermalCrystals.Ground.LiftRegularity
