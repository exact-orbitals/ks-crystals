module

public import ThermalCrystals.Ground.HeldAwayFromNuclei
public import ThermalCrystals.Ground.SpectatorFormDensity

/-!
# The bound for all vectors of finite kinetic energy

The bound for an electron held away from the nuclei, extended from the domain of the operator to
the domain of the quadratic form by density. The constant and the set of positions of the held
electron do not change.
-/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open Interacting Spectator

/-- **An electron held away from the nuclei**, for every vector in the domain of the quadratic
form. -/
theorem GroundCell.held_away_form_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → let S := Λ.supercell l hl
      2*a < greenInjectivityRadius S ∧ ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys,
        (∀ p, crystalNucleus M p = c ∨ a ≤ ‖c-crystalNucleus M p‖) →
        5*a/24 ≤ ‖y-c‖ → ‖y-c‖ ≤ 19*a/24 →
        let z := greenProjection S y
        (∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
          -(D/a^2)*countForm (torusBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
        -(D/a^2)*countForm (torusBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨D, hD, bound⟩ := GroundCell.held_away_operator_lower
  refine ⟨D, hD, ?_⟩
  intro Λ a ha
  obtain ⟨L₀, large⟩ := bound (Λ := Λ) ha
  refine ⟨L₀, ?_⟩
  intro l hl hl₀ S
  obtain ⟨fit, form⟩ := large l hl hl₀
  refine ⟨fit, ?_⟩
  intro M E
  filter_upwards [form E] with y hy
  intro c sep hin hout z
  obtain ⟨hop, hstress⟩ := hy c sep hin hout
  exact ⟨E.spectatorForm_lower_of_operatorDomain
    (measurableSet_radialCoreBall S c (2*a)) hop, hstress⟩

end ThermalCrystals.Ground
