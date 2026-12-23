module

public import ThermalCrystals.Ground.HilbertHardyWeak

/-! # Hardy's inequality of higher order with integrals of real functions -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground
variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {J : List (Fin n) → Euclid n → H}

/-- The sum over all words of a given length of the integrals of the squared derivatives. -/
def hardyJetIntegral (J : List (Fin n) → Euclid n → H) : ℕ → List (Fin n) → ℝ
  | 0,w => ∫ x, ‖J w x‖^2
  | i+1,w => ∑ j, hardyJetIntegral J i (j::w)

omit [InnerProductSpace ℝ H] in
theorem hardyJetIntegral_nonneg (J : List (Fin n) → Euclid n → H) (i : ℕ) (w : List (Fin n)) :
    0 ≤ hardyJetIntegral J i w := by
  induction i generalizing w with
  | zero => exact integral_nonneg fun x => sq_nonneg _
  | succ i ih => exact Finset.sum_nonneg fun j _ => ih (j::w)

omit [InnerProductSpace ℝ H] in
/-- The sums for the family `z ↦ J (z ++ w)` are those of `J` at the extended words. -/
theorem hardyJetIntegral_append (J : List (Fin n) → Euclid n → H) (w : List (Fin n)) :
    ∀ (i : ℕ) (v : List (Fin n)),
      hardyJetIntegral (fun z => J (z ++ w)) i v = hardyJetIntegral J i (v ++ w)
  | 0, _ => rfl
  | i + 1, v => by
    simp only [hardyJetIntegral]
    exact Finset.sum_congr rfl fun j _ => hardyJetIntegral_append J w i (j :: v)

/-- The sum of the squared derivatives of a Sobolev function is finite and equals the sum of real
integrals. -/
theorem IsHilbertSobolevJet.energy_eq_ofReal (hJ : IsHilbertSobolevJet p J)
    (i : ℕ) (w : List (Fin n)) (h : i+w.length ≤ p) :
    hardyJetEnergy J i w = ENNReal.ofReal (hardyJetIntegral J i w) := by
  induction i generalizing w with
  | zero =>
    exact (ofReal_integral_eq_lintegral_ofReal
      ((hJ.memLp w (by omega)).integrable_norm_pow (by norm_num)) (ae_of_all _ fun x => sq_nonneg _)).symm
  | succ i ih =>
    rw [hardyJetIntegral, hardyJetEnergy, ENNReal.ofReal_sum_of_nonneg (fun j _ => hardyJetIntegral_nonneg J i (j::w))]
    exact Finset.sum_congr rfl fun j _ => ih (j::w) (by simp; omega)

theorem hardyIterationConstant_ne_top (n p : ℕ) : hardyIterationConstant n p ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem real_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hp : ∀ x, 0 ≤ f x)
    {C : ℝ≥0∞} (hc : C ≠ ⊤) {B : ℝ} (hB : 0 ≤ B) (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ C * ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C.toReal * B := by
  have hi : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).2
    (h.trans_lt (ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top))⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (integral_nonneg hp)]
    using And.intro hi hh

variable [CompleteSpace H]

/-- **Hardy's inequality of higher order**, with the integrability of the left side. -/
theorem hilbert_hardy_iterate_integral (hJ : IsHilbertSobolevJet p J) (hd : 2*p < n) :
    Integrable (fun x => ‖J [] x‖^2 * ‖x‖^(-(2*(p:ℝ)))) volume ∧
      (∫ x, ‖J [] x‖^2 * ‖x‖^(-(2*(p:ℝ)))) ≤
        (hardyIterationConstant n p).toReal * hardyJetIntegral J p [] := by
  apply real_bound (((hJ.memLp [] (by simp)).aestronglyMeasurable.norm.pow 2).mul
    (measurable_norm.pow_const _).aestronglyMeasurable)
    (fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (hardyIterationConstant_ne_top _ _) (hardyJetIntegral_nonneg _ _ _)
  rw [← hJ.energy_eq_ofReal p [] (by simp)]
  exact hilbert_hardy_iterate hJ hd

end ThermalCrystals.Ground
