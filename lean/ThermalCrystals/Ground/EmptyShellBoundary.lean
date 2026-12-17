import ThermalCrystals.Ground.EmptyShellColumn
import ThermalCrystals.Ground.EmptyShellClearance

/-! # Interstitial empty-shell bound for the physical ground cell

One constant controls the spectator form and its physical Rellich stress on
every embedded annulus. The count patch is fixed at the chart centre while
the receiver ranges across the annulus. The common receiver event covers
all antisymmetric operator-domain columns, including the physical one. -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

/-- The empty-shell bound with a prescribed chart radius. The size cutoff
depends only on the lattice and radius. The event in physical volume is
common to every admissible chart centre and operator-domain vector. -/
theorem GroundCell.emptyShell_form_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → let S := Λ.supercell l hl
      2*a < greenInjectivityRadius S ∧ ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys,
        (∀ p, crystalNucleus M p = c ∨ a ≤ ‖c-crystalNucleus M p‖) →
        5*a/24 ≤ ‖y-c‖ → ‖y-c‖ ≤ 19*a/24 →
        let z := greenProjection S y
        (∀ v : ColumnSpace S (spectators M l), SpectatorOperatorDomain E z v →
          -(D/a^2)*countForm (radialCoreBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
        -(D/a^2)*countForm (radialCoreBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨D,hD,bound⟩ := GroundCell.ae_physical_emptyShell_column_lower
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
