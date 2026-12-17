import ThermalCrystals.Ground.PartialWaveLift

/-! A common modulus turns small integrated mass into uniform decay.
The column spaces may vary with the cell, so take norms before passing to the limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal

namespace ThermalCrystals.Ground.ThinTrace

/-- No fixed Hölder exponent is needed. Choose the test radius once for the
requested tolerance, then use it at every centre and all later indices. -/
theorem uniform_of_small_mass {a : ℝ} (ha : 0 < a) (p : ℕ → Phys → ℝ)
    {mass : ℕ → ℝ} (vanish : Tendsto mass atTop (𝓝 0))
    (small : ∀ᶠ j in atTop, (∫⁻ y in ball (0 : Phys) a, ENNReal.ofReal (p j y ^ 2))
      ≤ ENNReal.ofReal (mass j))
    (modulus : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ y ∈ ball (0 : Phys) a, ∀ z ∈ ball (0 : Phys) a, dist z y < r → p j y ≤ p j z + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ y : Phys, ‖y‖ < a/2 → p j y ≤ ε := by
  intro ε hε
  obtain ⟨r, hr, osc⟩ := modulus (ε/2) (half_pos hε)
  let b := min r (a/2)
  have hb : 0 < b := lt_min hr (half_pos ha)
  have hv : 0 < volume.real (ball (0 : Phys) b) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hb).ne' measure_ball_lt_top.ne
  have ht : 0 < (ε/2)^2 * volume.real (ball (0 : Phys) b) := by positivity
  filter_upwards [small, osc, vanish.eventually (gt_mem_nhds ht)] with j bound close near
  intro y hy
  by_contra! big
  have inside : ball y b ⊆ ball (0 : Phys) a := by
    intro z hz
    have h₁ : dist z y < a/2 := (mem_ball.mp hz).trans_le (min_le_right _ _)
    rw [mem_ball]
    exact (dist_triangle z y 0).trans_lt (by rw [dist_zero_right]; linarith)
  have floor : ENNReal.ofReal ((ε/2)^2) * volume (ball y b) ≤ ENNReal.ofReal (mass j) := by
    rw [← setLIntegral_const]
    apply le_trans _ ((lintegral_mono_set inside).trans bound)
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 ?_)
    filter_upwards with z hz
    have h := close y (inside (mem_ball_self hb)) z (inside hz)
      ((mem_ball.mp hz).trans_le (min_le_left _ _))
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith : ε/2 ≤ p j z) 2)
  rw [show volume (ball y b) = volume (ball (0 : Phys) b) by
    rw [Measure.addHaar_ball_of_pos volume y hb, Measure.addHaar_ball_of_pos volume 0 hb],
    ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)] at floor
  exact (not_lt_of_ge floor) ((ENNReal.ofReal_lt_ofReal_iff ht).mpr near)

end ThermalCrystals.Ground.ThinTrace
