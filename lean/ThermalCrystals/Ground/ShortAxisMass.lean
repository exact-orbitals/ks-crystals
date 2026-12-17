import ThermalCrystals.Ground.TheoremJScalarGainParts

/-! Vanishing axis mass passes to every continuous pointwise limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.JOrigin

/-- Fatou gives vanishing almost everywhere. Continuity on the open ball
then gives the axis condition at every point of that ball. -/
theorem zero_of_axis_mass_on {L : ℝ} {f : ℕ → Phys → ℂ} {g : Phys → ℂ}
    (c : ContinuousOn g (ball 0 L))
    (lim : ∀ y ∈ ball (0 : Phys) L, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (mass : Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L, ‖f n y‖ₑ ^ 2) atTop (𝓝 0))
    (meas : ∀ n, ContinuousOn (f n) (ball 0 L)) :
    ∀ y ∈ ball (0 : Phys) L, g y = 0 := by
  let μ := (volume : Measure Phys).restrict (ball 0 L)
  let F := fun (n : ℕ) (y : Phys) => ‖f n y‖ₑ ^ 2
  have hm (n) : AEMeasurable (F n) μ :=
    ((meas n).aestronglyMeasurable measurableSet_ball).eNorm.pow_const (2 : ℕ)
  have ht : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (‖g y‖ₑ ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact ENNReal.Tendsto.pow (n := 2) (lim y hy).eNorm
  have hzero : (∫⁻ y, ‖g y‖ₑ ^ 2 ∂μ) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      _ = ∫⁻ y, liminf (fun n => F n y) atTop ∂μ :=
        lintegral_congr_ae (ht.mono fun y hy => hy.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ y, F n y ∂μ) atTop := lintegral_liminf_le' hm
      _ = 0 := mass.liminf_eq
  have hm' : AEMeasurable (fun y => ‖g y‖ₑ ^ 2) μ :=
    (c.aestronglyMeasurable measurableSet_ball).eNorm.pow_const (2 : ℕ)
  have ae : g =ᵐ[μ] fun _ => 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hm').mp hzero] with y hy
    simpa using hy
  intro y hy
  exact Measure.eqOn_open_of_ae_eq ae isOpen_ball c continuousOn_const hy

end ThermalCrystals.Ground.JOrigin
