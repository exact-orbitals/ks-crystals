module

public import ThermalCrystals.Ground.RadialRemainder
public import ThermalCrystals.Ground.OneHoleShiftedExteriorForm
public import ThermalCrystals.Ground.OneTagTrace
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The error of the trace in the variable of the first electron -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set

namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

/-- The cut-off lifted column at `X` differs from the trace at `X = 0` by at most `ε ‖X‖ ^ (3/2)`
for almost every `X` in a small ball, and the difference is antisymmetric in the spectators. The
size `L` of the supercell does not depend on the state; the radius of the ball may. -/
theorem maskedTrace_remainder
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ Z σ : ℝ}
    (hc : OneHoleCentre M c ρ Z) (hσ : 0 < σ) (d : ℕ) :
    ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
      (a : Fin (2*d+1)) (ε : ℝ), 0 < ε → ∃ b : ℝ, 0 < b ∧
      ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)).restrict (ball 0 b),
        let D := oneHoleMaskedLiftedProfile E c Z σ d a X -
          oneHoleMaskedTrace E c Z σ d a
        Transport.ColumnSpectatorAntisymm (Λ.supercell l hl) D ∧
          ‖D‖ ≤ ε * ‖X‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨r, _, _, _, L, hr, _, _, _, _, data⟩ := one_tag_trace_jet M c ρ Z σ hc hσ d
  refine ⟨L, ?_⟩
  intro l hl late E a ε hε
  obtain ⟨_, _, _, J, hJ, rad, base, hz, _, _⟩ := data l hl late E a
  obtain ⟨b, hb, small⟩ := radialJet_remainder (d := d) (J := J)
    (f := oneHoleMaskedLiftedProfile E c Z σ d a) hJ rad hr base hz hε
  refine ⟨b, hb, ?_⟩
  filter_upwards [small,
    ae_restrict_of_ae (ae_columnSpectatorAntisymm_oneHoleLiftedProfile E c Z d a)]
    with X hX hanti
  exact ⟨Transport.columnSpectatorAntisymm_sub
    (columnSpectatorAntisymm_oneHoleSmoothMask _ _ _ hanti)
    (columnSpectatorAntisymm_oneHoleMaskedTrace E c Z σ d a), hX⟩

end ThermalCrystals.Ground
