import ThermalCrystals.Ground.TheoremJSecondTraceCore
import ThermalCrystals.Ground.TheoremJSecondTraceStatements
import ThermalCrystals.Ground.TwoHoleRadialHarnack
import ThermalCrystals.Ground.TwoHoleReceiverStatement

/-!
# The second-trace identification from Theorem M

`theoremJ_secondTrace_identification_of_receiver` proves
`theoremJ_secondTrace_identification_statement` from `twoHole_receiver_statement`, called the receiver
below. For one mask scale `δ`, the lifted-mode jet bound of the receiver
gives a jet of `J₀ U` only (`J₀` the `8 δ` mask). The second trace is read through `J_δ`, so the receiver is
instantiated twice. The lifted mode `U` does not depend on the mask scale.

* The receiver at `δ` gives the jet `J_K0` of `J_{8δ} U`, which is the jet of the conclusion, with its
  norm bound and base clause;
* The receiver at `δ / 16` gives a jet of `J_{δ/2} U`. Since `2 (δ / 2) ≤ δ`, the mask identity gives
  `J_δ U = J_δ (J_{δ/2} U)`, which is continuous on the chart, so the ball averages defining the
  second trace converge (`twoHoleSecondTrace_eq_of_inner_jets`).

The chart radii are the minima, and `L₀` the maximum, of the two instances; `C` is the constant
of the instance at `δ`. Both instances use `ε = 1/4` and one smear `η` whose radius is below both
`ρ₀`, built from the radial bump `exists_positive_radial_smear`
(`exists_neutralSmear_greenSmear`).
-/

noncomputable section
open MeasureTheory Metric

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

open private exists_positive_radial_smear from ThermalCrystals.Ground.TwoHoleRadialHarnack

/-- Every positive radius carries a neutral smear whose profile is a Green smear of that radius. -/
theorem exists_neutralSmear_greenSmear {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : NeutralSmear, GreenSmear ρ η.profile := by
  obtain ⟨κ, h, -⟩ := exists_positive_radial_smear hρ
  exact ⟨NeutralSmear.mk κ h.smooth
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ)
      (h.support_ball.trans ball_subset_closedBall))
    h.nonneg h.radial h.mass_one, h⟩

/-- **The second-trace identification from Theorem M.** The receiver statement implies the second-trace identification. -/
theorem theoremJ_secondTrace_identification_of_receiver (h2L : twoHole_receiver_statement) :
    theoremJ_secondTrace_identification_statement := by
  intro Λ M c p_R r₀ s₀ hcd m₀ R Z ζ
  obtain ⟨δ₀, hδ₀, hδ⟩ := h2L M c p_R r₀ s₀ hcd m₀ (1 / 4) (by norm_num) (by norm_num)
  refine ⟨δ₀, hδ₀, fun δ hδpos hδle => ?_⟩
  obtain ⟨rA, hrA, -, sA, hsA, -, CsA, -, LA, CA, hCA, hA'⟩ := hδ δ hδpos hδle
  obtain ⟨rB, hrB, -, sB, hsB, -, CsB, -, LB, CB, -, hB'⟩ :=
    hδ (δ / 16) (by positivity) (by linarith)
  refine ⟨min rA rB, lt_min hrA hrB, min sA sB, lt_min hsA hsB, max LA LB, CA, hCA, ?_⟩
  intro l hlL hl E hN K J₀ d hd a
  obtain ⟨gA, QA, hdA, -⟩ := hA' l (le_trans (le_max_left _ _) hlL) hl E hN
  obtain ⟨gB, QB, hdB, -⟩ := hB' l (le_trans (le_max_right _ _) hlL) hl E hN
  obtain ⟨⟨J_K0, -, hJ, hJn, -, -, -, -, -, hbase⟩, -⟩ := hdA d hd a
  obtain ⟨⟨J_K4, -, hJ4, -, -, -, -, -, -, hbase4⟩, -⟩ := hdB d hd a
  have hsub_r : ∀ x : PartialWaveSpace d, x ∈ ball 0 (min rA rB) → x ∈ ball 0 rA ∧ x ∈ ball 0 rB :=
    fun x hx => ⟨ball_subset_ball (min_le_left _ _) hx, ball_subset_ball (min_le_right _ _) hx⟩
  have hsub_s : ∀ x : Phys, x ∈ ball 0 (min sA sB) → x ∈ ball 0 sA ∧ x ∈ ball 0 sB :=
    fun x hx => ⟨ball_subset_ball (min_le_left _ _) hx, ball_subset_ball (min_le_right _ _) hx⟩
  have h₀ : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 (min rA rB) → z.2 ∈ ball 0 (min sA sB) →
        J_K0 [] [] z =
          E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHoleLiftedMode hN c R Z ζ d a z) := by
    filter_upwards [hbase] with z hz h1 h2
    exact hz (hsub_r _ h1).1 (hsub_s _ h2).1
  have h₄ : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 (min rA rB) → z.2 ∈ ball 0 (min sA sB) →
        J_K4 [] [] z =
          E.twoHolePhysicalSmoothMask c R (8 * (δ / 16)) (E.twoHoleLiftedMode hN c R Z ζ d a z) := by
    filter_upwards [hbase4] with z hz h1 h2
    exact hz (hsub_r _ h1).2 (hsub_s _ h2).2
  refine ⟨J_K0, hJ, hJn, h₀, fun y hy => ?_⟩
  exact E.twoHoleSecondTrace_eq_of_inner_jets hN c R Z ζ (by positivity) (by linarith) d a
    (by omega) (by norm_num) (by omega) (by norm_num) hJ4 hJ (lt_min hrA hrB) h₄ h₀ hy

end ThermalCrystals.Ground
