import ThermalCrystals.WarmLatticeOpenInputs
import ThermalCrystals.GibbsFarFieldCollar
import ThermalCrystals.PhysicalSpectatorOneBodyHardy
import ThermalCrystals.SharedCountHardyPoleCover
import ThermalCrystals.SharedCountCalibratedPoleCore
import ThermalCrystals.SharedCountCalibratedEntropy

/-!
# Positive temperature: assembled statements

* `gibbsWardPassage_of_moment_transfer_majorant`: the Gibbs–Ward passage with the floor
  discharged; its hypotheses are the count moment, the shell transfer and the short-force
  majorant.
* `calibrated_hardy_loss_closed`: the near-nuclear Hardy loss of the calibrated count
  trial, from the classical pole cover and the quantum Hardy core.
* `gibbs_count_exp_moment_of_readout_and_chart`: the uniform exponential local count
  moment from the calibrated energy readout and the entropy product chart only.
-/

namespace ThermalCrystals.PhysicalBoundary

/-- The collar relocation cost, closed. -/
theorem collarRelocationCost_closed {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) : CollarRelocationCost Λ M β :=
  collarRelocationCost_of_farField M hβ (collarFarFieldCost_proved M hβ)

/-- The Gibbs–Ward passage with the floor and every Euclidean premise discharged. -/
theorem gibbsWardPassage_of_moment_transfer_majorant {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (moment : GibbsCountExpMoment Λ M β) (transfer : TaggedShellTransfer Λ M β)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      UniformShortForceMajorant Λ M β η) :
    GibbsWardPassage Λ M β :=
  gibbsWardPassage_physical hβ (collarRelocationCost_closed M hβ) moment transfer major

/-- **Hardy loss of the calibrated count trial, closed.** -/
theorem calibrated_hardy_loss_closed {Λ : Lattice} {W : ℝ} (d : CalibratedData W)
    (M : NeutralMotif Λ) (β : ℝ) : ∃ CH : ℝ → ℝ → ℝ, CalibratedHardyLoss d M β CH :=
  calibrated_hardy_loss_of_cover (fun w x hx => calibrated_nuclearShortLoss_le_nuclearTruncField w x hx)
    (fun w => w.measurable_nuclear.aestronglyMeasurable)

/-- The uniform exponential local count moment from the energy readout and the entropy
product chart (the Hardy loss is discharged). -/
theorem gibbs_count_exp_moment_of_readout_and_chart (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W,
      ∀ (M : NeutralMotif Λ) (β : ℝ), 0 < β → ∀ (CE Z : ℝ → ℝ → ℝ),
      CalibratedEnergyReadout d M β CE → CalibratedEntropyChart d M β Z →
      ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
        ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
          let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
          (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
          (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
            D / (1 - Real.exp (-c / 2)) := by
  obtain ⟨W, hW, d, main⟩ := gibbs_count_exp_moment_of_calibrated_chart Λ
  refine ⟨W, hW, d, fun M β hβ CE Z readout chart => ?_⟩
  obtain ⟨CH, hardy⟩ := calibrated_hardy_loss_closed d M β
  exact main M β hβ CE CH Z readout hardy chart

end ThermalCrystals.PhysicalBoundary
