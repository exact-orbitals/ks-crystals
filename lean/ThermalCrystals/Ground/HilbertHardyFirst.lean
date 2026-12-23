module

public import ThermalCrystals.Ground.HilbertHardyIntegral

/-! # Hardy's inequality for a function with a weak gradient -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def firstJet (f : Euclid n → H) (g : Fin n → Euclid n → H) : List (Fin n) → Euclid n → H
  | [] => f
  | j :: _ => g j

private theorem firstJet_weak {f : Euclid n → H} {g : Fin n → Euclid n → H}
    (hf : MemLp f 2 (volume : Measure (Euclid n))) (hg : ∀ j, MemLp (g j) 2 (volume : Measure (Euclid n)))
    (hw : HasHilbertWeakGradientN f g) : IsHilbertSobolevJet 1 (firstJet f g) where
  memLp w _ := by cases w with | nil => exact hf | cons j _ => exact hg j
  weak w h := by cases w with | nil => exact hw | cons j w => simp at h

variable [CompleteSpace H]

/-- Hardy's inequality for an `L²` function with a weak gradient in `L²`, with integrals of real
functions. -/
theorem hilbert_hardy_first_integral (hd : 2 < n) {f : Euclid n → H} {g : Fin n → Euclid n → H}
    (hf : MemLp f 2 (volume : Measure (Euclid n))) (hg : ∀ j, MemLp (g j) 2 (volume : Measure (Euclid n)))
    (hw : HasHilbertWeakGradientN f g) :
    Integrable (fun x => ‖f x‖^2 * ‖x‖^(-(2:ℝ))) (volume : Measure (Euclid n)) ∧
      (∫ x, ‖f x‖^2 * ‖x‖^(-(2:ℝ))) ≤ ((2/((n:ℝ)-2))^2) * ∑ j, ∫ x, ‖g j x‖^2 := by
  simpa [firstJet, hardyIterationConstant, hardyJetIntegral, ENNReal.toReal_ofReal (sq_nonneg _)] using
    hilbert_hardy_iterate_integral (firstJet_weak hf hg hw) (by simpa using hd)

end ThermalCrystals.Ground
