import ThermalCrystals.Ground.EmptyShellBoundary
import ThermalCrystals.Ground.SpectatorFormDensity

/-! # The empty-shell bound on the spectator form domain

`GroundCell.emptyShell_form_lower` bounds the spectator form on antisymmetric columns with
`H²` slices. The density step `GroundCell.spectatorForm_lower_form_of_operator` extends a bound
of that shape to every column of the form domain (`H¹` slices). This file states the result:
the receiver event, the constant, the size cutoff and the count patch are unchanged. -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

/-- **(FB) on the form domain.** The empty-shell bound with a prescribed chart radius, for
every column of the spectator form domain at almost every receiver of the annulus. -/
theorem GroundCell.emptyShell_form_lower_form :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → let S := Λ.supercell l hl
      2*a < greenInjectivityRadius S ∧ ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys,
        (∀ p, crystalNucleus M p = c ∨ a ≤ ‖c-crystalNucleus M p‖) →
        5*a/24 ≤ ‖y-c‖ → ‖y-c‖ ≤ 19*a/24 →
        let z := greenProjection S y
        (∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
          -(D/a^2)*countForm (radialCoreBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
        -(D/a^2)*countForm (radialCoreBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨D, hD, bound⟩ := GroundCell.emptyShell_form_lower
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
  exact ⟨E.spectatorForm_lower_form_of_operator
    (measurableSet_radialCoreBall S c (2*a)) hop, hstress⟩

end ThermalCrystals.Ground
