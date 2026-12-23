module

public import ThermalCrystals.Ground.HilbertHardyCutoffs
public import ThermalCrystals.Ground.HilbertSobolevJet

/-! # Iteration of Hardy's inequality -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The constant of the iterated Hardy inequality. -/
def hardyIterationConstant (n p : ℕ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range p, ENNReal.ofReal ((2 / ((n:ℝ)-2*((j:ℝ)+1))) ^ 2)

private theorem weighted_gradient_split {n : ℕ} {G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∀ j, Measurable (G j)) (hp : ∀ j x, 0 ≤ G j x) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, G j x) * ‖x‖^s)) =
      ∑ j, ∫⁻ x, ENNReal.ofReal (G j x * ‖x‖^s) := by
  rw [← lintegral_finsetSum (f := fun i x => ENNReal.ofReal (G i x * ‖x‖^s)) Finset.univ (fun i _ => ENNReal.measurable_ofReal.comp
    ((hm i).mul (measurable_norm.pow_const s)))]
  refine lintegral_congr fun x => ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => mul_nonneg (hp i x) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Iteration of the weighted Hardy inequality on smooth functions. Only the derivatives of the
highest order appear on the right. -/
theorem hilbert_hardy_iterate_smooth {m p : ℕ} (hdim : 2*p < m+1)
    (J : List (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)) → H) (w : List (Fin (m+1)))
    (hd : ∀ z, ContDiff ℝ 1 (J z))
    (hmL : ∀ z : List (Fin (m+1)), z.length < w.length + p → MemLp (J z) 2 volume)
    (hj : ∀ z j x, fderiv ℝ (J z) x (EuclideanSpace.single j (1:ℝ)) = J (j::z) x) :
    ∫⁻ x, ENNReal.ofReal (‖J w x‖ ^ 2 * ‖x‖ ^ (-(2*(p:ℝ)))) ≤
      hardyIterationConstant (m+1) p * hardyJetEnergy J p w := by
  induction p generalizing w with
  | zero => simp [hardyJetEnergy, hardyIterationConstant]
  | succ p ih =>
    have hm : (2:ℝ)*p + 2 < (m:ℝ)+1 := by exact_mod_cast (by omega : 2*p+2 < m+1)
    have h := HardyCutoff.hardy_step_of_memL2 m (p:ℝ) (Nat.cast_nonneg _) (by linarith) (hd w) (hmL w (by omega))
    change _ ≤ _ * ∫⁻ x, ENNReal.ofReal ((∑ j, ‖fderiv ℝ (J w) x (EuclideanSpace.single j (1:ℝ))‖^2) * _) at h
    simp_rw [hj] at h
    rw [weighted_gradient_split (G := fun j x => ‖J (j::w) x‖^2)
      (fun j => ((hd _).continuous.norm.pow 2).measurable) (fun j x => sq_nonneg _)] at h
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ih (by omega) (j::w) (fun z hz => hmL z (by simp only [List.length_cons] at hz; omega)))
    rw [← Finset.mul_sum] at hsum
    have ha : - (2 * ((p+1:ℕ):ℝ)) = - (2*(p:ℝ)+2) := by push_cast; ring
    rw [ha]
    refine h.trans ((mul_le_mul_right hsum _).trans_eq ?_)
    simp only [hardyJetEnergy, hardyIterationConstant, Finset.prod_range_succ]
    have he : (m:ℝ)-2*p-1 = ((m+1:ℕ):ℝ)-2*((p:ℝ)+1) := by push_cast; ring
    rw [he]
    ac_rfl

/-- The iterated partial derivatives of a smooth function along a word of coordinates. -/
def hardyCartesianDerivative (f : EuclideanSpace ℝ (Fin n) → H) :
    List (Fin n) → EuclideanSpace ℝ (Fin n) → H
  | [] => f
  | j :: w => fun x => fderiv ℝ (hardyCartesianDerivative f w) x (EuclideanSpace.single j (1:ℝ))

theorem hardyCartesianDerivative_smooth {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : ContDiff ℝ ∞ f) (w : List (Fin n)) : ContDiff ℝ ∞ (hardyCartesianDerivative f w) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hardyCartesianDerivative_compact {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : HasCompactSupport f) (w : List (Fin n)) : HasCompactSupport (hardyCartesianDerivative f w) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.fderiv_apply ℝ _

end ThermalCrystals.Ground
