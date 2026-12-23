module

public import ThermalCrystals.Ground.SecondTraceAverages
public import ThermalCrystals.Ground.NestedTwoTagMasks
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-!
# The second trace from two masked jets

`twoHoleSecondTrace` is `V(y) = exp(-ζ‖y‖) • limUnder (𝓝[>] 0) (ρ ↦ ⨍_{ball((0,y),ρ)} J_δ U)`,
with `J_δ` the smooth mask at the scale `δ` and `U` the lifted mode. Given a jet whose base is
`J_δ U`, the masked trace `J₀ V(y)`, with `J₀` the mask at the scale `8 δ`, is the value on the axis
of a jet of `J₀ U`.

Proof. By `mixed_pointValue` the point values of both jets are continuous and equal to the
bases almost everywhere. On the box ball of radius `min r (s - ‖y‖)` about `(0, y)` the averages
of `J_δ U` are averages of the continuous point value of `J₃`. The Lebesgue-point lemma
(`limUnder_setAverage_ball_of_ae_eq`) gives the limit `mixedPointValue J₃ 0 y`.
The masks satisfy `J₀ ∘ J_δ = J₀`, so
`J₀ ∘ (point value of J₃)` and the point value of `J₀'` are continuous and agree almost
everywhere on the open chart, hence at `(0, y)`.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Filter Topology Set

namespace ThermalCrystals.Ground

/-- The box ball about `(0, y)` of radius `min r (s - ‖y‖)` lies in the chart
`ball 0 r × ball 0 s`. -/
theorem mem_chart_of_mem_ball_axis {d : ℕ} {r s : ℝ} {y : Phys}
    {z : MixedSobolev.PartialWaveSpace d × Phys} (hz : z ∈ ball ((0 : MixedSobolev.PartialWaveSpace d), y) (min r (s - ‖y‖))) :
    z.1 ∈ ball 0 r ∧ z.2 ∈ ball 0 s := by
  rw [mem_ball, Prod.dist_eq] at hz
  have h1 : dist z.1 0 < min r (s - ‖y‖) := lt_of_le_of_lt (le_max_left _ _) hz
  have h2 : dist z.2 y < min r (s - ‖y‖) := lt_of_le_of_lt (le_max_right _ _) hz
  refine ⟨mem_ball.2 (lt_of_lt_of_le h1 (min_le_left _ _)), mem_ball_zero_iff.2 ?_⟩
  have h2' : ‖z.2 - y‖ < s - ‖y‖ := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le h2 (min_le_right _ _)
  have htri : ‖z.2‖ ≤ ‖y‖ + ‖z.2 - y‖ := by
    calc ‖z.2‖ = ‖y + (z.2 - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖z.2 - y‖ := norm_add_le _ _
  linarith

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The second trace is the axis value of a continuous version of `J_δ U`.** If `J_δ U` equals a
continuous `g` almost everywhere on the chart, then `V(y) = exp(-ζ‖y‖) • g (0, y)` for
`‖y‖ < s`. -/
theorem twoHoleSecondTrace_eq_of_continuous (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3)
    (c R : Phys) (Z ζ δ : ℝ) (d : ℕ) (a : Fin (2 * d + 1))
    {g : MixedSobolev.PartialWaveSpace d × Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (hg : Continuous g) {r s : ℝ} (hr : 0 < r)
    (hgU : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        E.twoHoleSmoothMask c R δ (E.twoHoleLiftedMode hN c R Z ζ d a z) = g z)
    {y : Phys} (hy : ‖y‖ < s) :
    E.twoHoleSecondTrace hN c R Z ζ δ d a y = Real.exp (-ζ * ‖y‖) • g ((0 : MixedSobolev.PartialWaveSpace d), y) := by
  have ht : 0 < min r (s - ‖y‖) := lt_min hr (by linarith)
  have hlim := limUnder_setAverage_ball_of_ae_eq
    (μ := (volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)))
    (f := fun z => E.twoHoleSmoothMask c R δ (E.twoHoleLiftedMode hN c R Z ζ d a z))
    (x := ((0 : MixedSobolev.PartialWaveSpace d), y)) ht ?_ hg.continuousOn
  · unfold twoHoleSecondTrace
    rw [hlim]
  · filter_upwards [hgU] with z hz hzb
    obtain ⟨h1, h2⟩ := mem_chart_of_mem_ball_axis hzb
    exact hz h1 h2

end GroundCell

end ThermalCrystals.Ground
