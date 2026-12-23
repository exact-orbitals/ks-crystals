module

public import ThermalCrystals.ReferenceMeasure
public import ThermalCrystals.BottomLower.Moments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-! Positive energy moments of the Fermi–Dirac occupations are bounded by powers of the
occupations. -/

open MeasureTheory Filter
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity

/-- `f (max y 0)^j ≤ C β^(-j) f^α` for the Fermi–Dirac occupation `f` at energy `y`, with a
constant that does not depend on `β`. -/
theorem fd_scaled_positive_moment {α : ℝ} (hα : α < 1) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {β : ℝ}, 0 < β → ∀ y : ℝ,
      fd β 0 y * (max y 0)^j ≤ (C / β^j) * (fd β 0 y)^α := by
  obtain ⟨C, hC, H⟩ := BottomLower.fd_positive_moment_bound (β:=1) zero_lt_one
    (r:=(j:ℝ)) hα (by positivity)
  refine ⟨C,hC,fun {β} hβ y => ?_⟩
  have h := H (β*y)
  have hfd : fd 1 0 (β*y) = fd β 0 y := by simp [fd]
  have hm : max (β*y) 0 = β * max y 0 := by rw [mul_max_of_nonneg _ _ hβ.le, mul_zero]
  rw [hfd,hm,Real.rpow_natCast,mul_pow] at h
  apply (le_div_iff₀ (pow_pos hβ j)).mpr ?_ |>.trans_eq (show
      C * (fd β 0 y)^α / β^j = (C / β^j) * (fd β 0 y)^α by ring)
  linarith only [h]

end ThermalCrystals.PrescribedDensity
