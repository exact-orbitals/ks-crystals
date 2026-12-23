module

public import ThermalCrystals.StateMixture

/-! The canonical Gibbs law of a supercell is a probability measure, and its one-electron measure
on the primitive cell has mass equal to the nuclear charge `q` of the motif. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Interacting

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The Gibbs law of the configuration is a probability measure. -/
instance GibbsCell.probability (B : GibbsCell M β l hl) : IsProbabilityMeasure B.configurationLaw :=
  B.toMixture.probability

/-- The one-electron measure per primitive cell has mass `q`. -/
theorem GibbsCell.mass (B : GibbsCell M β l hl) : B.primitiveMeasure Set.univ = (M.q : ℝ≥0∞) :=
  B.toMixture.mass

/-- The Gibbs expectation of a nonnegative observable is the weighted sum of its expectations in the
eigenstates. -/
theorem GibbsCell.lintegral_observable (B : GibbsCell M β l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂B.configurationLaw) =
      ∑' n, ENNReal.ofReal (canonicalGibbs B.levels n) *
        ∫⁻ x, ENNReal.ofReal (‖B.ψ n x‖^2) * F x ∂fermionConfigMeasure (Λ.supercell l hl) _ :=
  B.toMixture.lintegral_observable F hF

/-- For a bounded nonnegative observable the expectations in the eigenstates are summable, and
their weighted sum is the Gibbs expectation. -/
theorem GibbsCell.bounded_observable (B : GibbsCell M β l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ) (hF : Measurable F)
    {C : ℝ} (bounds : ∀ x, 0 ≤ F x ∧ F x ≤ C) :
    let term := fun n => canonicalGibbs B.levels n *
      ∫ x, ‖B.ψ n x‖^2 * F x ∂fermionConfigMeasure (Λ.supercell l hl) _
    Summable term ∧ ∑' n, term n = ∫ x, F x ∂B.configurationLaw :=
  B.toMixture.bounded_observable F hF bounds

/-- Every weak limit of the one-electron measures also has mass `q`. -/
theorem mass_of_gibbsLimit {t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3)} {ν : Measure Cell}
    (H : IsGibbsLimit M β t ν) : ν.real Set.univ = M.q := by
  obtain ⟨_, l, hl, B, -, -, h⟩ := H
  have one := h (1 : C(Cell, ℝ))
  have hlim : Tendsto (fun _ : ℕ => (M.q : ℝ)) atTop (𝓝 (ν.real Set.univ)) := by
    simpa [MeasureTheory.measureReal_def, GibbsCell.mass] using one
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end ThermalCrystals.Interacting
