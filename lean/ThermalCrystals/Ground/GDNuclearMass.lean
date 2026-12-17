import ThermalCrystals.Ground.OneHoleNuclearChartMass
import ThermalCrystals.Ground.OneHoleTraceMoments
import ThermalCrystals.Ground.TransportChart

/-!
# Order-zero mass on the exact nuclear ball

The count centre is free. Use its second moment at twice the input
cutoff radius, without comparing that radius to the GT field patch.
The first derivative and fractional Fourier estimates remain separate.
-/

open MeasureTheory Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- The weighted slice mass is bounded uniformly over all observation
points and harmonics on the very same trace. -/
theorem cfinalGD_nuclear_mass_of_slim_jet
    (hJet : oneHole_trace_jet_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀) (k : ℕ) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
        (hn : spectators M l = (spectators M l - 1) + 1) (a : Fin (2 * k + 1)) (y : Phys),
        let S := Λ.supercell l hl
        let z := oneHoleMaskedTrace E c Z δ k a
        (∫⁻ x in closedBall y (2 * r₀),
          ‖nuclearRestCountMul S (spectators M l - 1) y (2 * r₀)
            (singleSelection S hn z (Transport.cellPoint S x))‖ₑ ^ 2 ∂(volume : Measure Phys)) ≤
          ENNReal.ofReal C := by
  obtain ⟨C, L, hC, hcount⟩ := oneHole_uniform_trace_count_moments_of_slim_jet hJet
    M c ρ_c Z δ hc hδ k (2 * r₀) (by positivity) 1
  obtain ⟨Lfit, hfit⟩ := Transport.chartFits_supercell Λ (2 * r₀)
  refine ⟨C, max L Lfit, hC, fun l hl hL E hn a y => ?_⟩
  exact oneHoleNuclear_masked_physical_chart_mass_le E c y Z δ k a hn
    (r := 2 * r₀) (C := C) (by positivity) (hfit l hl (le_of_max_le_right hL))
    (hcount l hl (le_of_max_le_left hL) E a y)

end ThermalCrystals.Ground
