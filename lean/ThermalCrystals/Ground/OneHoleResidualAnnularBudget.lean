import ThermalCrystals.Ground.OneHoleResidualAnnularWidths
import ThermalCrystals.Ground.OneHoleTraceMoments
import ThermalCrystals.Ground.OneHoleJetRowEquation
import ThermalCrystals.Ground.MaskedJetCollarResidual
import ThermalCrystals.Ground.OneHoleIndependentFieldStatements

/-! # Combined one-hole check for the actual annular kinetic budget

This check joins the collar estimate to the independent observation
patch statement. The last two imports belong to their respective companion
branches. The sector equation and the recovered trace use the same column.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic Transport FieldWeightedJets

namespace AnnularResidual

private theorem collar_data (Λ : Lattice) {d : ℝ} (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧
    ∀ (l : ℕ) (hl : 1 ≤ l) (c : Phys) (n : ℕ),
      let S := Λ.supercell l hl
      let z := cellPoint S c
      let R := oneHolePhysRadius Λ d
      CollarMaskData S c R (max R (s3aBoxConst Λ * (2*d))) M₁ M₂
        (oneHoleSmoothRep z (d/(l:ℝ)) n) (oneHoleSmoothDerivatives S n z (d/(l:ℝ))) := by
  obtain ⟨M₁, M₂, h₁, h₂, data⟩ := literal_collar Λ hd
  refine ⟨M₁, M₂, h₁, ?_⟩
  intro l hl c n S z R
  obtain ⟨off, bound⟩ := data l hl c n
  refine CollarMaskData.mono_out (r_out := s3aBoxConst Λ * (2*d)) ?_ h₁ h₂ (le_max_right _ _)
  exact {
    symm := oneHoleSmoothRep_perm z (d/(l:ℝ)) n
    mem_Icc := fun q => ⟨oneHoleSmoothSymbol_nonneg z (d/(l:ℝ)) n (0,0,q),
      oneHoleSmoothRep_le_one z (d/(l:ℝ)) n q⟩
    zero_of_inside := fun q h => (off q h).1
    d_zero_of_inside := fun i j q h => ((off q h).2 i j).1
    dd_zero_of_inside := fun i j q h => ((off q h).2 i j).2
    d_le := fun i j q => (bound i j q).1
    dd_le := fun i j q => (bound i j q).2
  }

private theorem patch_of_mask {S : Lattice} {n : ℕ} (U : Set Cell)
    (z : Cell) (δ : ℝ) (u v : ColumnSpace S n) (same : oneHoleSmoothMask S n z δ u = v)
    (C : ℝ)
    (bound : (∑' k : ℕ, ∑ σ : Fin 2,
      ∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q) *
        ∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ j : Fin 3, ‖hardySectorGradient S
            (mult S (oneHoleSmoothRep z δ n) (columnSlice u k σ)) i j q‖ ^ 2)
        ∂fermionConfigMeasure S n) ≤ ENNReal.ofReal C) :
    patchCost S U v ≤ ENNReal.ofReal C := by
  rw [← same, patchCost]
  simp_rw [oneHoleSmoothMask_slice]
  exact bound

end AnnularResidual

open AnnularResidual

/-- The uniform budget is on the trace with mask width δ/4. The observation
window still has physical radius s3aBoxConst Λ * (2*δ). -/
theorem oneHole_uniform_residual_local_kinetic_of_restored_field
    (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement)
    (hField : oneHole_restored_field_small_smear_statement) :
    oneHole_uniform_residual_local_kinetic_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  let d := δ/4
  have hd : 0 < d := by unfold d; positivity
  let R := oneHolePhysRadius Λ d
  have hR : 0 < R := oneHolePhysRadius_pos Λ hd
  obtain ⟨e, he, pad, room, fit⟩ := interior_width Λ hd
  obtain ⟨η, δ_sm, r_η, b, Cf, Lf, hη, hsm, sep, hs, hb, hsmall, hfit, _, hf, field⟩ :=
    hField M c ρ_c Z e hc he k R hR
  obtain ⟨Cn, Ln, hn, count⟩ := oneHole_uniform_trace_count_moments_of_slim_jet hJet
    M c ρ_c Z e hc he k b hb 2
  obtain ⟨_, CK, _, _, Lj, _, _, _, _, _, jet⟩ := hJet M c ρ_c Z e hc he k
  obtain ⟨CF, LF, hF, force⟩ := exterior_forcing hJet hIncrement M c ρ_c Z e hc he k
  obtain ⟨Lr, recover⟩ := recover_trace hJet M c ρ_c Z hc he pad k
  obtain ⟨Lt, chart⟩ := chartFits_supercell Λ (8*b)
  obtain ⟨M₁, M₂, h₁, collar⟩ := collar_data Λ hd
  obtain ⟨P, hP, patch⟩ := collar_patch_weighted_kinetic_le M η
    (r_a := R) (r_in := max R (s3aBoxConst Λ * (2*d))) (M_aux₂ := M₂)
    hη hsm sep hs hb hsmall (hfit.trans fit) (le_max_left _ _) h₁
    (Real.sqrt CK) CF Cf Cn (Real.sqrt_nonneg _) hF hf hn
  obtain ⟨K, hK, pay⟩ := patch_cover (s3aBoxConst Λ * (2*δ)) b P hb hP
  refine ⟨K, max (max Lf Ln) (max (max Lj LF) (max Lr Lt)), hK, ?_⟩
  intro l hl hL E a S W v
  let n := spectators M l
  let z := cellPoint S c
  let u := oneHoleMaskedTrace E c Z e k a
  obtain ⟨hMass, dom, _⟩ := jet l hl (by omega) E a
  obtain ⟨F, cap, op, eq⟩ := force l hl (by omega) E a
  have weak : LocalHoleWeakEquation E c (s3aBoxConst Λ * (2*e)) u F :=
    localHoleWeakEquation_of_ae_on_hole (E := E) (c := c) (u := u) (F_rhs := F) op.memH2 eq
  have same : oneHoleSmoothMask S n z (d/(l:ℝ)) u = v := recover l hl (by omega) E a
  apply pay S n c v
  intro y
  apply patch_of_mask _ z (d/(l:ℝ)) u v same P
  exact patch l hl E c y room (chart l hl (by omega))
    (oneHoleSmoothRep z (d/(l:ℝ)) n) (oneHoleSmoothDerivatives S n z (d/(l:ℝ)))
    (collar l hl c n) u F dom weak (Real.le_sqrt_of_sq_le hMass) cap
    (field l hl (by omega) E a) (count l hl (by omega) E a)

end ThermalCrystals.Ground
