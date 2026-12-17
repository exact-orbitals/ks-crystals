import ThermalCrystals.Ground.CrossRadiusCoefficientStep
import ThermalCrystals.Ground.CrossRadiusMaskSelection
import ThermalCrystals.Ground.CrossRadiusALimit
import ThermalCrystals.Ground.TangentTraceAssembly

/-!
# The coefficient step from the trace asymptotics alone

`oneHole_coefficient_step` takes the cross-radius items (d) mask selection and (c) the positive limit of
the normalized mass as named hypotheses. Both are now theorems: (b) is
`crossRadiusIntegrated_holds`, (d) is `crossRadiusMaskSelection_of_integrated` and (c) is
`crossRadiusALimit_holds`. The result below keeps only the harmonic trace asymptotics statement, the common premises and (T-ii).
-/

noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-- **Coefficient step (e), from the trace asymptotics, the premises and (T-ii).** -/
theorem oneHole_coefficient_step_of_trace {M : NeutralMotif Λ}
    (G : GroundSequence M) (n : Cell → ℝ) (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ)
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (hP : CrossRadiusPremises G n c ρ K m η) (hTangentTrace : TangentTraceLimit G n c m η) :
    ∃ δ > (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ j₀ : ℕ,
      (∀ j ≥ j₀, (a₀ / (4 * crossRadiusI m η)) ^ 2 ≤
        ∑ a : Fin (2 * m + 1),
          ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m a‖ ^ 2) ∧
      (∀ j ≥ j₀, ∃ a : Fin (2 * m + 1),
        a₀ / (4 * crossRadiusI m η * Real.sqrt (2 * (m : ℝ) + 1)) ≤
          ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m a‖) ∧
      (∀ (k : ℕ), k < m → ∀ a : Fin (2 * k + 1),
        Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ k a‖)
          atTop (𝓝 0)) :=
  oneHole_coefficient_step G n c ρ K m η htrace hP hTangentTrace
    (crossRadiusMaskSelection_of_integrated (crossRadiusIntegrated_holds G n c ρ K m η))
    (crossRadiusALimit_holds G n c ρ K m η)

/-- A set of cross-radius premises at one degree is a set of premises at every degree: only the
profile mentions the degree, and `CrossRadiusProfile.change_degree` moves it. -/
theorem CrossRadiusPremises.change_degree {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (hP : CrossRadiusPremises G n c ρ K m η) (m' : ℕ) : CrossRadiusPremises G n c ρ K m' η := by
  obtain ⟨r₁, r₂, hprofile⟩ := hP.profile
  exact ⟨hP.countMoment, hP.uniformH2, hP.uniformTagKinetic, hP.separation_pos, hP.separated,
    hP.anchored, hP.density_limit, ⟨r₁, r₂, hprofile.change_degree m'⟩, hP.count_threshold⟩

end ThermalCrystals.Ground
