import ThermalCrystals.Ground.HilbertHardyIntegral

/-! # The ordinary one-step Hardy inequality for a single weak gradient -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def firstJet (f : E n → H) (g : Fin n → E n → H) : List (Fin n) → E n → H
  | [] => f
  | j :: _ => g j

private theorem firstJet_weak {f : E n → H} {g : Fin n → E n → H}
    (hf : MemLp f 2 (volume : Measure (E n))) (hg : ∀ j, MemLp (g j) 2 (volume : Measure (E n)))
    (hw : HasHilbertWeakGradientN f g) : IsHilbertSobolevJet 1 (firstJet f g) where
  memLp w _ := by cases w with | nil => exact hf | cons j _ => exact hg j
  weak w h := by cases w with | nil => exact hw | cons j w => simp at h

variable [CompleteSpace H]


/-- Finite real-integral form for a single L² weak gradient. -/
theorem hilbert_hardy_first_integral (hd : 2 < n) {f : E n → H} {g : Fin n → E n → H}
    (hf : MemLp f 2 (volume : Measure (E n))) (hg : ∀ j, MemLp (g j) 2 (volume : Measure (E n)))
    (hw : HasHilbertWeakGradientN f g) :
    Integrable (fun x => ‖f x‖^2 * ‖x‖^(-(2:ℝ))) (volume : Measure (E n)) ∧
      (∫ x, ‖f x‖^2 * ‖x‖^(-(2:ℝ))) ≤ ((2/((n:ℝ)-2))^2) * ∑ j, ∫ x, ‖g j x‖^2 := by
  simpa [firstJet, hardyIterationConstant, hardyJetIntegral, ENNReal.toReal_ofReal (sq_nonneg _)] using
    hilbert_hardy_iterate_integral (firstJet_weak hf hg hw) (by simpa using hd)

end ThermalCrystals.Ground
