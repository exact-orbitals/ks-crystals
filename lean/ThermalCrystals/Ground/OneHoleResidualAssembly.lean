import ThermalCrystals.Ground.OneHoleFormTrace

/-! # Assembling the remaining inputs of the one-hole lifted regularity statement -/

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic Transport

/-- Uniform global L² residual of the masked harmonic trace. -/
def oneHole_uniform_trace_residual_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (C_res : ℝ) (L_res : ℕ), 0 ≤ C_res ∧
        ∀ l (hl : 1 ≤ l), L_res ≤ l →
          ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
            let z := oneHoleMaskedTrace E c Z δ k a
            ∃ R_z : ColumnSpace (Λ.supercell l hl) (spectators M l),
              IsOneHoleSpectatorResidual E c z R_z ∧ ‖R_z‖ ≤ C_res

/-- Uniform restored smeared field energy of the masked trace on each translated patch. -/
def oneHole_uniform_trace_field_moment_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (r_fld r_η C_fld : ℝ) (η_smear : NeutralSmear) (L_fld : ℕ),
        0 < r_fld ∧ 0 < r_η ∧ GreenSmear r_η η_smear.profile ∧
        ‖toCoordCLM Λ‖ * (r_fld + 2 * r_η) < 2 * δ ∧ 0 ≤ C_fld ∧
        ∀ l (hl : 1 ≤ l), L_fld ≤ l →
          ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y_fld : Phys),
            let S := Λ.supercell l hl
            let z := oneHoleMaskedTrace E c Z δ k a
            ∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 r_fld)
                (smearChart S E.cell.green η_smear (chargeList M hl x) (toCoord S y_fld)))
              ∂Transport.tagConfigLaw S (particles_succ M hl) (Transport.cellPoint S c) z ≤
              ENNReal.ofReal C_fld

/-- Uniform translated count moments of each fixed order of the masked harmonic trace. -/
def oneHole_uniform_trace_count_moments_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ) (r_patch : ℝ), 0 < r_patch → ∀ m_cnt : ℕ,
      ∃ (C_cnt : ℝ) (L_cnt : ℕ), 0 ≤ C_cnt ∧
        ∀ l (hl : 1 ≤ l), L_cnt ≤ l →
          ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y : Phys),
            let S := Λ.supercell l hl
            let n := spectators M l
            let z := oneHoleMaskedTrace E c Z δ k a
            ∫ p, (1 + taggedCount (radialCoreBall S y r_patch) p.2.2) ^ (2 * m_cnt) *
              ‖z p‖ ^ 2 ∂columnMeasure S n ≤ C_cnt

/-- The slim jet and the three remaining physical estimates assemble into
Statement (2), with every threshold chosen before the supercell and state. -/
theorem oneHole_lifted_regularity_and_residual_of_trace_estimates
    (hJet : oneHole_trace_jet_statement)
    (hRes : oneHole_uniform_trace_residual_statement)
    (hField : oneHole_uniform_trace_field_moment_statement)
    (hCount : oneHole_uniform_trace_count_moments_statement) :
    oneHole_lifted_regularity_and_residual_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨r_lift, C_K, C_Q, C_H, L_jet, hr, hrρ, hK, hQ, hH, dataJet⟩ :=
    oneHole_lifted_jet_of_trace_jet hJet M c ρ_c Z δ hc hδ k
  obtain ⟨C_res, L_res, hR, dataRes⟩ := hRes M c ρ_c Z δ hc hδ k
  obtain ⟨r_fld, r_η, C_fld, η_smear, L_fld, hf, hη, hSmear, hFit, hF, dataField⟩ :=
    hField M c ρ_c Z δ hc hδ k
  let L₀ := max L_jet (max L_res L_fld)
  refine ⟨r_lift, r_fld, r_η, C_K, C_Q, C_H, C_res, C_fld, η_smear, L₀,
    hr, hrρ, hf, hη, hSmear, hFit, hK, hQ, hH, hR, hF, ?_, ?_⟩
  · intro l hl hL E a
    obtain ⟨hj, hzK, hzQ⟩ := dataJet l hl ((le_max_left _ _).trans hL) E a
    have hRF : max L_res L_fld ≤ l := (le_max_right _ _).trans hL
    exact ⟨hj, dataRes l hl ((le_max_left _ _).trans hRF) E a, hzK, hzQ,
      dataField l hl ((le_max_right _ _).trans hRF) E a⟩
  · intro r_patch hPatch m_cnt
    obtain ⟨C_cnt, L_cnt, hC, dataCount⟩ := hCount M c ρ_c Z δ hc hδ k r_patch hPatch m_cnt
    refine ⟨C_cnt, max L₀ L_cnt, hC, le_max_left _ _, ?_⟩
    intro l hl hL
    exact dataCount l hl ((le_max_right _ _).trans hL)

end ThermalCrystals.Ground
