module

public import ThermalCrystals.Ground.OneTagTrace
public import ThermalCrystals.Ground.OneHoleTraceResidual
public import ThermalCrystals.Ground.OneHoleJetIncrementEstimate
public import ThermalCrystals.Ground.ColumnLocalEnergies

/-! The weighted local kinetic energy and count moments of the masked trace control its local energy
integrals. -/

@[expose] public section

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground

open Interacting Transport FieldWeightedJets AnnularResidual

/-- The kinetic energy, integrated squared count, short pair energy and count of the masked trace in
balls grown with radius D are bounded by C(1 + D³) uniformly in the supercell and ensemble. -/
theorem oneHole_trace_local_bounds {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) (η : NeutralSmear) {r : ℝ}
    (hη : GreenSmear r η.profile) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (D : ℝ), 0 ≤ D →
        let S := Λ.supercell l hl
        let z := oneHoleMaskedTrace E c Z δ k a
        columnKinetic S (torusBall S c (2 * D)) z +
          (∫⁻ q, ENNReal.ofReal (localCountSq S c (Metric.closedBall 0 (2 * D + r)) (5 * r) q +
            localPairEnergy S η (torusBall S c (2 * D)) q) ∂columnLaw S z) +
          (∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c (2 * D + r)) q)
            ∂columnLaw S z) ≤ ENNReal.ofReal (C * (1 + D ^ 3)) := by
  have hb : 0 < 4 * r := mul_pos (by norm_num) hη.radius_pos
  obtain ⟨W, hW, L₁, kin⟩ := oneHole_patch_kinetic M c hc hδ k hb
  obtain ⟨C₂, L₂, hC₂, count⟩ := oneHole_trace_count_moments
    M c ρ_c Z δ hc hδ k (4 * (4 * r)) (by positivity) 1
  obtain ⟨_, _, _, _, L₃, _, _, _, _, _, jet⟩ := one_tag_trace_jet M c ρ_c Z δ hc hδ k
  obtain ⟨L₄, fit⟩ := chartFits_supercell Λ (8 * (4 * r))
  obtain ⟨C, hC, budget⟩ := column_local_energies η hη le_rfl hC₂ hW
  refine ⟨C, hC, max (max L₁ L₂) (max L₃ L₄), fun l hl hL E a D hD => ?_⟩
  obtain ⟨-, dom, -⟩ := jet l hl (by omega) E a
  exact budget _ (fit l hl (by omega)) _ dom.memH1 (kin l hl (by omega) E a)
    (fun y => lintegral_count_pow_le _ (measurableSet_radialCoreBall _ _ _) 2
      (count l hl (by omega) E a y)) c D hD

end ThermalCrystals.Ground
