import ThermalCrystals.Ground.CFinalPatchInputs

/-!
# The uniform count threshold in retained GT

In `CFinalGDRetained`, the degree is fixed before GT supplies
the whole function C_cnt and one threshold. Layer A takes C_cnt before
choosing the budget and before D. The field `patch_count_moment_le` in
`FieldWeightedJetStatements` takes p and y after l, E and a.

Statement (2) in `OneHoleStatements` allows a different L_p for
each even moment 2p. Fix b and choose the corresponding pairs (B_p, L_p).
For l ≥ L_p the weight base is at least one, so the p moment is at most
the 2p moment. For L₀ ≤ l < L_p the spectator count is at most q L_p³.
The squared mass is already at most C_K4 throughout this second range.
Thus C_cnt(p) = max B_p ((1 + q L_p³)^p C_K4) works, including p = 0.
Both integrability assertions follow from `patchCountMoment_le_card`.
No supremum over L_p is needed.

The count proof chooses L₀ before b. It uses no field transfer or uniform estimate in the
power.
-/

namespace ThermalCrystals.Ground

open PhysicalBoundary FieldWeightedJets

/-- Keep the mass, residual and every count power at the same threshold
from one use of (2). The patch radius can still be chosen afterwards. -/
theorem cfinalGD_patchData_of_oneHole
    (h2 : oneHole_lifted_regularity_and_residual_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ (K B : ℝ) (L₀ : ℕ), 0 ≤ B ∧
      (∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
        let z := oneHoleMaskedTrace E c Z δ k a
        (∃ R_z : ColumnSpace (Λ.supercell l hl) (spectators M l),
          IsOneHoleSpectatorResidual E c z R_z ∧ ‖R_z‖ ≤ B) ∧ ‖z‖ ^ 2 ≤ K) ∧
      ∀ b : ℝ, 0 < b → ∃ C_cnt : ℕ → ℝ, (∀ p, 0 ≤ C_cnt p) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1))
          (p : ℕ) (y : Phys),
          ∫ w, (1 + taggedCount (radialCoreBall (Λ.supercell l hl) y b) w.2.2 : ℝ) ^ p *
              ‖oneHoleMaskedTrace E c Z δ k a w‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤ C_cnt p := by
  obtain ⟨r_lift, r_fld, r_η, C_K4, C_Q, C_H, C_res, C_fld, η, L₀,
    -, -, -, -, -, -, -, -, -, hres0, -, hmain, hcnt⟩ := h2 M c ρ_c Z δ hc hδ k
  refine ⟨C_K4, C_res, L₀, hres0, ?_, ?_⟩
  · intro l hl hL E a
    have h := hmain l hl hL E a
    exact ⟨h.2.1, h.2.2.1⟩
  · intro b hb
    exact cfinal_patchCount_uniform M c Z δ k L₀ C_K4
      (fun l hl hL E a => (hmain l hl hL E a).2.2.1) b (hcnt b hb)

end ThermalCrystals.Ground
