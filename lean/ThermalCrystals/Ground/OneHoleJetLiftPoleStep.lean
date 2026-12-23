module

public import ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
public import ThermalCrystals.Ground.ParentPoleTensor

/-! Hardy’s inequality controls the difference quotients of a pole-weighted column with a linear
zero. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- The Hardy upper bound for the Coulomb pole of charge Z with a common Cartesian gradient bound B.
-/
def oneHoleHardyBound (Z B : ℝ) : ℝ := Real.sqrt (Z^2 * (4*(3*B^2)))

theorem oneHole_primary_hardy (Z : ℝ) (q : Column 3 H) {B : ℝ} (h : OneHoleGradient q B) :
    ‖parentPrimaryPole Z q‖ ≤ oneHoleHardyBound Z B := by
  obtain ⟨g,weak,grad⟩ := h
  have column_sq (p : Column 3 H) : (∫ x, ‖p x‖^2) = ‖p‖^2 := by
    calc
      _ = ∫ x, (inner ℂ (p x) (p x)).re :=
        integral_congr_ae (.of_forall fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (p x)).symm)
      _ = (inner ℂ p p).re := by
        rw [L2.inner_def]
        exact integral_re (L2.integrable_inner (𝕜 := ℂ) p p)
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) p
  have intg (i : Fin 3) : Integrable (fun x => ‖g i x‖^2) volume :=
    (Lp.memLp (g i)).integrable_norm_pow (by norm_num)
  have sq : (∫ x, ∑ i, ‖g i x‖^2) ≤ 3*B^2 := by
    rw [integral_finsetSum _ (fun i _ => intg i)]
    simp only [column_sq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (grad i) 2)
  unfold oneHoleHardyBound
  have hard := hardy_hilbert_integral (0:Phys) (Lp.memLp q) (fun i => Lp.memLp (g i))
    (hasHilbertWeakGradientN_three_iff.mp weak)
  simp only [sub_zero] at hard
  apply Real.le_sqrt_of_sq_le
  rw [← column_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hard.trans (mul_le_mul_of_nonneg_left sq (by norm_num))) (sq_nonneg Z))
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [parentPrimaryPole_ae Z q g weak] with x e
  rw [e,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,norm_inv,
    Real.norm_eq_abs,abs_norm,inv_pow]
  ring

end ThermalCrystals.Ground.LiftRegularity
