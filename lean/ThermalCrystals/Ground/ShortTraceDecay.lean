import ThermalCrystals.Ground.ShortFormJet

/-! Uniform decay on the receiver ball implies decay of the axis mass. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained

theorem axis_mass {L : ℝ} {f : ℕ → Phys → ℂ}
    (small : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ y : Phys, ‖y‖ < L → ‖f n y‖ ≤ δ) :
    Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L, ‖f n y‖ₑ ^ 2) atTop (𝓝 0) := by
  have fin : volume (ball (0 : Phys) L) ≠ ∞ := measure_ball_lt_top.ne
  have ct : Continuous (fun δ : ℝ => ENNReal.ofReal δ ^ 2 * volume (ball (0 : Phys) L)) :=
    (ENNReal.continuous_mul_const fin).comp
      ((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal)
  have lim : Tendsto (fun δ : ℝ => ENNReal.ofReal δ ^ 2 * volume (ball (0 : Phys) L))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,cap⟩ := (pos.and (ENNReal.tendsto_nhds_zero.mp lim ε hε)).exists
  filter_upwards [small δ hδ] with n hn
  refine le_trans ?_ cap
  rw [← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
  rw [← ofReal_norm]
  exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal (hn y (mem_ball_zero_iff.mp hy))) 2

end ThermalCrystals.Ground.CFinalGDRetained
