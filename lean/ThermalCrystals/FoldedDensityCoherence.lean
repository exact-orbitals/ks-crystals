module

public import ThermalCrystals.FoldedDensitySchur
public import ThermalCrystals.FoldedDensityWeights
public import ThermalCrystals.FourierCoefficients

/-! # Fourier coefficients of a density from shifted amplitudes

The Fourier coefficients of a density are correlations of amplitudes `u` whose frequency is
shifted. If the squares of the amplitudes with the weight `1 + |q|²` are summable, then so are the
weighted squares of the coefficients. -/

@[expose] public noncomputable section
open Complex
open scoped ComplexConjugate
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- The sum of the inverse squared weights over all frequencies. -/
private def reciprocalSum := ∑' k : Mode, ((modeWeight k)^2)⁻¹

private theorem reciprocal_neg (a : Mode) :
    HasSum (fun n : Mode => ((modeWeight (a-n))⁻¹)^2) reciprocalSum := by
  apply ((Equiv.neg Mode).hasSum_iff.mpr (reciprocal_weight_sum a)).congr_fun
  intro n
  change ((modeWeight (a-n))⁻¹)^2 = ((modeWeight (a + -n))⁻¹)^2
  rw [sub_eq_add_neg]

/-- **The weighted sum of the squared Fourier coefficients** is at most a constant times the
square of the weighted sum of the squared amplitudes. The proof uses the Cauchy–Schwarz inequality
and the sum of the inverse squared weights along the shifts. -/
theorem folded_coherence_square {I : Type*} (q : I → Mode) (e : Mode → I ≃ I)
    (shift : ∀ n i, q (e n i) = q i + n) (u : I → ℂ) (z : Mode → ℂ)
    (hz : ∀ n, HasSum (fun i => conj (u (e n i))*u i) (z n))
    (he : Summable fun i => (modeWeight (q i)*‖u i‖)^2) :
    Summable (fun n => (modeWeight n*‖z n‖)^2) ∧
    (∑' n, (modeWeight n*‖z n‖)^2) ≤
      16 * (∑' k : Mode, ((modeWeight k)^2)⁻¹) *
        (∑' i, (modeWeight (q i)*‖u i‖)^2)^2 := by
  let w := fun i => modeWeight (q i)
  let b := fun i => w i*‖u i‖
  let E := ∑' i, b i^2
  have nn i : 0 ≤ b i := mul_nonneg (modeWeight_pos _).le (norm_nonneg _)
  have hinv n i : q ((e n).symm i) = q i-n := by
    have a := shift n ((e n).symm i)
    rw [Equiv.apply_symm_apply] at a
    rw [a]
    abel
  let h n i := (w ((e n).symm i))⁻¹
  let k n i := (w (e n i))⁻¹
  have left i : HasSum (fun n => h n i ^ 2) reciprocalSum := by
    simpa only [h,w,hinv] using reciprocal_neg (q i)
  have right i : HasSum (fun n => k n i ^ 2) reciprocalSum := by
    simpa only [k,w,shift,reciprocalSum] using reciprocal_weight_sum (q i)
  let A n := ∑' i, b ((e n).symm i) * (b i*h n i)
  let B n := ∑' i, b (e n i) * (b i*k n i)
  have ha : Summable (fun n => A n^2) ∧ (∑' n, A n^2) ≤ reciprocalSum*E^2 :=
    shifted_correlations_sq b he e h fun i => ⟨(left i).summable,(left i).tsum_eq.le⟩
  have hb : Summable (fun n => B n^2) ∧ (∑' n, B n^2) ≤ reciprocalSum*E^2 :=
    shifted_correlations_sq b he (fun n => (e n).symm) k fun i => ⟨(right i).summable,(right i).tsum_eq.le⟩
  have normTerm n i : ‖conj (u (e n i))*u i‖ = ‖u (e n i)‖*‖u i‖ := by simp
  have hs : Summable (fun i => ‖u i‖^2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ he
    intro i
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact le_mul_of_one_le_left (norm_nonneg _) (by unfold modeWeight; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have leftTerm n : Summable (fun i => b (e n i)*‖u i‖) :=
    (cs_sum_sq ((e n).summable_iff.mpr he) hs).1
  have rightTerm n : Summable (fun i => ‖u (e n i)‖*b i) :=
    (cs_sum_sq ((e n).summable_iff.mpr hs) he).1
  have aEq n : A n = ∑' i, b (e n i)*‖u i‖ := by
    unfold A
    rw [←(e n).tsum_eq (fun i => b ((e n).symm i) * (b i * h n i))]
    apply tsum_congr
    intro i
    simp only [h,Equiv.symm_apply_apply]
    dsimp only [b,w]
    field_simp [(modeWeight_pos _).ne']
  have bEq n : B n = ∑' i, ‖u (e n i)‖*b i := by
    apply tsum_congr
    intro i
    dsimp only [k,b,w]
    field_simp [(modeWeight_pos _).ne']
  have nb n : modeWeight n*‖z n‖ ≤ 2*(A n+B n) := by
    have sn := (hz n).summable.norm
    rw [aEq,bEq,←(leftTerm n).tsum_add (rightTerm n),←tsum_mul_left,←(hz n).tsum_eq]
    apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sn) (modeWeight_pos _).le).trans
    rw [←tsum_mul_left]
    apply (sn.mul_left _).tsum_le_tsum _ (((leftTerm n).add (rightTerm n)).mul_left _)
    intro i
    rw [normTerm]
    have wgt := primitiveWeight_shift_le (q i) n
    rw [←shift] at wgt
    exact (mul_le_mul_of_nonneg_right wgt (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by
      dsimp only [b,w]; ring)
  have sqBound n : (modeWeight n*‖z n‖)^2 ≤ 8*(A n^2+B n^2) := by
    have p := nb n
    have r := pow_le_pow_left₀ (mul_nonneg (modeWeight_pos _).le (norm_nonneg _)) p 2
    nlinarith [sq_nonneg (A n-B n)]
  have budget := (ha.1.add hb.1).mul_left 8
  have sum := Summable.of_nonneg_of_le (fun n => sq_nonneg _) sqBound budget
  refine ⟨sum, (sum.tsum_le_tsum sqBound budget).trans ?_⟩
  rw [tsum_mul_left,ha.1.tsum_add hb.1]
  change _ ≤ 16*reciprocalSum*E^2
  linarith [ha.2,hb.2]

end ThermalCrystals.ForceBalance
