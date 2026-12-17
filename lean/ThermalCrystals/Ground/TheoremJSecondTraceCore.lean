import ThermalCrystals.Ground.TheoremJSecondTraceLebesgue
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-!
# The second trace from two masked jets (core identification)

`twoHoleSecondTrace` is `V(y) = exp(-ζ‖y‖) • limUnder (𝓝[>] 0) (ρ ↦ ⨍_{ball((0,y),ρ)} J_δ U)`,
with `J_δ` the smooth mask at the scale `δ` and `U` the lifted mode. This module identifies
`J₀ V(y)` (`J₀` the `8 δ` mask) with the axis point value of a jet of `J₀ U`, given a second jet
whose base is `J_δ U`.


Proof. By D4 (`mixed_pointValue`) the point values of both jets are continuous and equal to the
bases almost everywhere. On the box ball of radius `min r (s - ‖y‖)` about `(0, y)` the averages
of `J_δ U` are averages of the continuous point value of `J₃`. The Lebesgue-point leaf
(`limUnder_setAverage_ball_of_ae_eq`) therefore gives the limit `mixedPointValue J₃ 0 y`.
By the mask identity (`twoHolePhysicalSmoothMask_eight_comp`), `J₀ ∘ J_δ = J₀`, so
`J₀ ∘ (point value of J₃)` and the point value of `J₀'` are continuous and agree almost
everywhere on the open chart, hence at `(0, y)`.
-/

noncomputable section
open MeasureTheory Metric Filter Topology Set

namespace ThermalCrystals.Ground

/-- The box ball about `(0, y)` of radius `min r (s - ‖y‖)` lies in the chart
`ball 0 r × ball 0 s`. -/
theorem mem_chart_of_mem_ball_axis {d : ℕ} {r s : ℝ} {y : Phys}
    {z : PartialWaveSpace d × Phys} (hz : z ∈ ball ((0 : PartialWaveSpace d), y) (min r (s - ‖y‖))) :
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
    {g : PartialWaveSpace d × Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (hg : Continuous g) {r s : ℝ} (hr : 0 < r)
    (hgU : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        E.twoHolePhysicalSmoothMask c R δ (E.twoHoleLiftedMode hN c R Z ζ d a z) = g z)
    {y : Phys} (hy : ‖y‖ < s) :
    E.twoHoleSecondTrace hN c R Z ζ δ d a y = Real.exp (-ζ * ‖y‖) • g ((0 : PartialWaveSpace d), y) := by
  have ht : 0 < min r (s - ‖y‖) := lt_min hr (by linarith)
  have hlim := limUnder_setAverage_ball_of_ae_eq
    (μ := (volume : Measure (PartialWaveSpace d × Phys)))
    (f := fun z => E.twoHolePhysicalSmoothMask c R δ (E.twoHoleLiftedMode hN c R Z ζ d a z))
    (x := ((0 : PartialWaveSpace d), y)) ht ?_ hg.continuousOn
  · unfold twoHoleSecondTrace
    rw [hlim]
  · filter_upwards [hgU] with z hz hzb
    obtain ⟨h1, h2⟩ := mem_chart_of_mem_ball_axis hzb
    exact hz h1 h2

/-- **Core identification from an inner mask.** Given a jet `J₄` of `J_{δ'} U` with `0 < δ'` and
`2 δ' ≤ δ`, and a jet `J₀'` of `J₀ U` on the chart (`J₀` the `8 δ` mask),
`J₀ V(y) = exp(-ζ‖y‖) • mixedPointValue J₀' 0 y` for `‖y‖ < s`. By the mask identity
`J_δ U = J_δ (J_{δ'} U)`, which is continuous on the chart. -/
theorem twoHoleSecondTrace_eq_of_inner_jets (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3)
    (c R : Phys) (Z ζ : ℝ) {δ δ' : ℝ} (hδ' : 0 < δ') (hδδ' : 2 * δ' ≤ δ) (d : ℕ)
    (a : Fin (2 * d + 1)) {a₄ b₄ a₀ b₀ : ℕ} (ha₄ : 2 * d + 3 < 2 * a₄) (hb₄ : 3 < 2 * b₄)
    (ha₀ : 2 * d + 3 < 2 * a₀) (hb₀ : 3 < 2 * b₀)
    {J₄ J₀' : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (hJ₄ : IsMixedSobolevJet a₄ b₄ J₄) (hJ₀ : IsMixedSobolevJet a₀ b₀ J₀')
    {r s : ℝ} (hr : 0 < r)
    (h₄ : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        J₄ [] [] z = E.twoHolePhysicalSmoothMask c R δ' (E.twoHoleLiftedMode hN c R Z ζ d a z))
    (h₀ : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        J₀' [] [] z =
          E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHoleLiftedMode hN c R Z ζ d a z))
    {y : Phys} (hy : ‖y‖ < s) :
    E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHoleSecondTrace hN c R Z ζ δ d a y) =
      Real.exp (-ζ * ‖y‖) • mixedPointValue J₀' 0 y := by
  have hδ : 0 < δ := by linarith
  obtain ⟨_, _, hD₄⟩ := mixed_pointValue.{0} (2 * d + 3) 3 a₄ b₄ ha₄ hb₄
  obtain ⟨hc₄, hae₄, -⟩ := hD₄ _ J₄ hJ₄
  obtain ⟨_, _, hD₀⟩ := mixed_pointValue.{0} (2 * d + 3) 3 a₀ b₀ ha₀ hb₀
  obtain ⟨hc₀, hae₀, -⟩ := hD₀ _ J₀' hJ₀
  have hV := E.twoHoleSecondTrace_eq_of_continuous hN c R Z ζ δ d a
    (g := fun z => E.twoHolePhysicalSmoothMask c R δ (mixedPointValue J₄ z.1 z.2))
    ((E.twoHolePhysicalSmoothMask c R δ).continuous.comp hc₄) hr ?_ hy
  swap
  · filter_upwards [h₄, hae₄] with z k p hz1 hz2
    rw [p, k hz1 hz2, E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ' hδδ']
  have hW : IsOpen (ball (0 : PartialWaveSpace d) r ×ˢ ball (0 : Phys) s) :=
    isOpen_ball.prod isOpen_ball
  have heqOn : EqOn
      (fun z : PartialWaveSpace d × Phys =>
        E.twoHolePhysicalSmoothMask c R (8 * δ) (mixedPointValue J₄ z.1 z.2))
      (fun z : PartialWaveSpace d × Phys => mixedPointValue J₀' z.1 z.2)
      (ball (0 : PartialWaveSpace d) r ×ˢ ball (0 : Phys) s) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (PartialWaveSpace d × Phys)))
      ?_ hW ((E.twoHolePhysicalSmoothMask c R (8 * δ)).continuous.comp hc₄).continuousOn
      hc₀.continuousOn
    rw [EventuallyEq, ae_restrict_iff' hW.measurableSet]
    filter_upwards [h₄, h₀, hae₄, hae₀] with z k₄ k₀ p₄ p₀ hz
    rw [p₄, p₀, k₄ hz.1 hz.2, k₀ hz.1 hz.2,
      E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ' (by linarith)]
  have hmem : ((0 : PartialWaveSpace d), y) ∈ ball (0 : PartialWaveSpace d) r ×ˢ ball (0 : Phys) s :=
    ⟨mem_ball_self hr, mem_ball_zero_iff.2 (lt_of_lt_of_le hy le_rfl)⟩
  have key := heqOn hmem
  dsimp only at key hV
  rw [hV, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    map_smul, E.twoHolePhysicalSmoothMask_eight_comp c R hδ, key]

end GroundCell

end ThermalCrystals.Ground
