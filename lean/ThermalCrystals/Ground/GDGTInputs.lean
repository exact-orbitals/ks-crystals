import ThermalCrystals.Ground.GDGTCount
import ThermalCrystals.Ground.CFinalGlueStatements
import ThermalCrystals.Ground.OneHoleTraceMoments
import ThermalCrystals.Ground.OneHoleResidualAnnularField

/-!
# GT from the slim jet and uniform trace residual
-/

open MeasureTheory

namespace ThermalCrystals.Ground

open PhysicalBoundary FieldWeightedJets

/-- The small-smear conclusion supplies the translated field clause of (2).
Only the patch coordinates change. The tagged electron stays at c. -/
theorem cfinalGD_traceField_of_smallSmear
    (hfld : oneHole_restored_field_small_smear_statement) :
    oneHole_uniform_trace_field_moment_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨η, δ_sm, r, b, C, L, hη, -, -, -, hb, h4r, hbδ, -, hC, hpatch⟩ :=
    hfld M c ρ_c Z δ hc hδ k 1 one_pos
  have hfit : ‖toCoordCLM Λ‖ * (b + 2 * r) < 2 * δ := by
    have hrad : b + 2 * r ≤ (3 / 2 : ℝ) * oneHolePhysRadius Λ δ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrad (norm_nonneg (toCoordCLM Λ))
    rw [mul_left_comm ‖toCoordCLM Λ‖ (3 / 2 : ℝ)] at hmul
    linarith only [hmul, mul_oneHolePhysRadius_le Λ hδ.le, hδ]
  refine ⟨b, r, C, η, L, hb, hη.radius_pos, hη, hfit, hC, ?_⟩
  intro l hl hL E a y
  have h := hpatch l hl hL E a (y - c)
  refine (lintegral_congr fun x => ?_).trans_le h
  rw [fieldEnergy_smearChart_patch _ _ _ _ c (y - c) b, show c + (y - c) = y by abel]

/-- Use one threshold for the mass, residual and all count powers.
The small-smear data determine the actual GT patch and its field threshold. -/
theorem cfinalGD_patchInputs_of_trace_data
    (hJet : oneHole_trace_jet_statement)
    (hRes : oneHole_uniform_trace_residual_statement) :
    cfinal_oneHole_patch_moment_inputs_statement := by
  have hfld : oneHole_restored_field_small_smear_statement :=
    oneHole_restored_field_of_even_patch hJet
  have h2 : oneHole_lifted_regularity_and_residual_statement :=
    oneHole_lifted_regularity_and_residual_of_slim_jet_and_physical_estimates
      hJet hRes (cfinalGD_traceField_of_smallSmear hfld)
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨K, B, L₀, hB, hmain, hcnt⟩ :=
    cfinalGD_patchData_of_oneHole h2 M c ρ_c Z δ hc hδ k
  obtain ⟨η, δ_sm, r, b, F, L₁, hη, hsm, hlat, h2r, hb, h4r, hbδ, -, hF, hfield⟩ :=
    hfld M c ρ_c Z δ hc hδ k 1 one_pos
  obtain ⟨C_cnt, hCc, hcount⟩ := hcnt b hb
  refine ⟨η, δ_sm, r, b, Real.sqrt K, B, F, C_cnt, max L₀ L₁, hη, hsm, hlat, h2r, hb,
    h4r, hbδ, Real.sqrt_nonneg _, hB, hF, hCc, fun l hl hL E a => ?_⟩
  obtain ⟨⟨R_z, hR, hRle⟩, hz⟩ := hmain l hl (le_of_max_le_left hL) E a
  exact ⟨(isHoleSpectatorResidual_of_oneHole hR).opDomain,
    jetHasHole_mono hbδ (hasHole_oneHoleMaskedTrace E c Z hδ k a),
    Real.le_sqrt_of_sq_le hz, ⟨R_z, isHoleSpectatorResidual_of_oneHole hR, hRle⟩,
    fun v₀ => hfield l hl (le_of_max_le_right hL) E a v₀,
    fun p y => hcount l hl (le_of_max_le_left hL) E a p y⟩

end ThermalCrystals.Ground
