import ThermalCrystals.Ground.TwoHoleTheoremMCuspReduction

/-! # Theorem M: weights of the normalized bare tensor test -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- The first-tag inverse gauge is placed on the test rather than used
to replace the kinetic or forcing jet. -/
def twoHoleTheoremM_bare_mass_test {d : ℕ} (κ : ℝ) (χ : PartialWaveSpace d → ℝ)
    (X : PartialWaveSpace d) : ℝ :=
  Real.exp (-κ * ‖X‖) * χ X

def twoHoleTheoremM_bare_kinetic_test {d : ℕ} (κ Z : ℝ) (χ : PartialWaveSpace d → ℝ)
    (X : PartialWaveSpace d) : ℝ :=
  Real.exp (-κ * ‖X‖) *
    (-(1 / 2 : ℝ) * twoHoleTheoremM_delta χ X - (Z / ‖X‖) * χ X)

theorem twoHoleTheoremM_bare_mass_test_memLp {d : ℕ} (κ : ℝ) (χ : PartialWaveSpace d → ℝ)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    MemLp (twoHoleTheoremM_bare_mass_test κ χ) 2 volume := by
  have h : Continuous (fun X : PartialWaveSpace d => Real.exp (-κ * ‖X‖)) := by fun_prop
  exact (h.mul hχ).memLp_of_hasCompactSupport hc.mul_left

/-- Both normalized first-tag weights are square integrable on a punctured
compact test, with no separate integrability requirement on the bare mode. -/
theorem twoHoleTheoremM_bare_kinetic_test_memLp {d : ℕ}
    (κ Z : ℝ) (χ : PartialWaveSpace d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport χ) :
    MemLp (twoHoleTheoremM_bare_kinetic_test κ Z χ) 2 volume := by
  have hd : Continuous (twoHoleTheoremM_delta χ) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (twoHoleTheoremM_part_smooth i (twoHoleTheoremM_part_smooth i hχ)).continuous
  have hdc : HasCompactSupport (twoHoleTheoremM_delta χ) :=
    hc.mono' fun _ h => by
      by_contra hn
      exact h (twoHoleTheoremM_delta_zero_off _ hn)
  have hp : Continuous (fun X : PartialWaveSpace d => (Z / ‖X‖) * χ X) := by
    apply continuous_iff_continuousAt.mpr
    intro X
    by_cases hx : X = 0
    · subst X
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp away] with X h
      simp [h]
    · exact ((continuousAt_const.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hx)).mul hχ.continuous.continuousAt)
  have hpc : HasCompactSupport (fun X : PartialWaveSpace d => (Z / ‖X‖) * χ X) := hc.mul_left
  have heal : Continuous (fun X : PartialWaveSpace d => Real.exp (-κ * ‖X‖)) := by fun_prop
  exact (heal.mul ((hd.const_mul _).sub hp)).memLp_of_hasCompactSupport
    ((hdc.mul_left.sub hpc).mul_left)

end ThermalCrystals.Ground
