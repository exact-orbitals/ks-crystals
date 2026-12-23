module

public import ThermalCrystals.Ground.EmptyShellCount
public import ThermalCrystals.Ground.NucleiIsolated

/-!
# The energy with one electron held away from the nuclei

There is a number `D`, the same for all crystals, with the following property. If the ball of
radius `a` about `c` contains no nucleus other than possibly `c`, then for large `l`, for almost
every `y` with `5a/24 ≤ |y - c| ≤ 19a/24`, the energy with one electron held at `y` is at least
`E₀ ‖v‖² - (D/a²) ⟨v, (1 + N)² v⟩`, where `N` is the number of other electrons in the ball of
radius `2a` about `c`. This is shown here for vectors `v` in the domain of the operator.
-/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open Interacting Spectator

/-- **An electron held away from the nuclei.** The size `L₀` depends only on the lattice and on
`a`. For almost every position `y` of the held electron the bound holds for all centres `c` and
for all vectors in the domain of the operator, in particular for the ground state. -/
theorem GroundCell.held_away_operator_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → let S := Λ.supercell l hl
      2*a < greenInjectivityRadius S ∧ ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys,
        (∀ p, crystalNucleus M p = c ∨ a ≤ ‖c-crystalNucleus M p‖) →
        5*a/24 ≤ ‖y-c‖ → ‖y-c‖ ≤ 19*a/24 →
        let z := greenProjection S y
        (∀ v : ColumnSpace S (spectators M l), SpectatorOperatorDomain E z v →
          -(D/a^2)*countForm (torusBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
        -(D/a^2)*countForm (torusBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨D,hD,bound⟩ := GroundCell.ae_held_away_lower
  refine ⟨D,hD,?_⟩
  intro Λ a ha
  obtain ⟨L₀,fit⟩ := exists_supercell_injectivity_gt Λ (2*a)
  refine ⟨L₀,?_⟩
  intro l hl large S
  have embedded := fit l hl large
  refine ⟨embedded,?_⟩
  intro M E
  filter_upwards [bound E] with y hy
  intro c sep hin hout
  exact hy ha (lt_trans (by linarith : 2*(a/8) < 2*a) embedded) c hin hout (fun s n => sep ⟨s,n⟩)

end ThermalCrystals.Ground
