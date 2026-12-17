import ThermalCrystals.Ground.ShortMeasured

/-! The physical cubic estimate passes to the continuous residual. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- The estimates at each tolerance can start on different tails. Continuity
of the limit then gives the bound also on the axes. -/
theorem cubic_cap {d : ℕ} {L B : ℝ} {f : ℕ → Chart d → ℂ} {g : Chart d → ℂ}
    (hg : ContinuousOn g (ball 0 L))
    (conv : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (bound : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖f n z‖ ≤ B * ‖z.2‖^3 * (‖z.1‖^(3/2 : ℝ) + δ)) :
    ∀ z ∈ ball (0 : Chart d) L, ‖g z‖ ≤ B * ‖z.2‖^3 * ‖z.1‖^(3/2 : ℝ) := by
  let δ := fun k : ℕ => 1 / (k+1 : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have step (k : ℕ) : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖g z‖ ≤ B * ‖z.2‖^3 * (‖z.1‖^(3/2 : ℝ) + δ k) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (bound (δ k) (by unfold δ; positivity))
    have shift : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
    have tail := fun n : ℕ => hN (n+N) (Nat.le_add_left _ _)
    filter_upwards [conv,ae_all_iff.mpr tail] with z hz cap
    exact le_of_tendsto' (hz.norm.comp shift.tendsto_atTop) cap
  let F := fun z : Chart d => B * ‖z.2‖^3 * ‖z.1‖^(3/2 : ℝ)
  have cap : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ‖g z‖ ≤ F z := by
    filter_upwards [ae_all_iff.mpr step] with z hz
    have ht := (hδ.const_add (‖z.1‖^(3/2 : ℝ))).const_mul (B * ‖z.2‖^3)
    simpa only [F,add_zero] using ge_of_tendsto' ht hz
  have hc : Continuous F := (continuous_const.mul (continuous_snd.norm.pow 3)).mul
    (continuous_fst.norm.rpow_const fun _ => Or.inr (by norm_num))
  have eq := Measure.eqOn_open_of_ae_eq (cap.mono fun _ h => min_eq_left h)
    isOpen_ball (hg.norm.inf hc.continuousOn) hg.norm
  exact fun _ hz => min_eq_left_iff.mp (eq hz)

end ThermalCrystals.Ground.JOrigin
