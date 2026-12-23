module

public import ThermalCrystals.Ground.OneHoleResidualAnnularWidths
public import ThermalCrystals.Ground.OneHoleTraceMoments
public import ThermalCrystals.Ground.OneHoleJetRowEquation
public import ThermalCrystals.Ground.SelectedSpectatorKinetic
public import ThermalCrystals.Ground.OneHoleJetIncrementEstimate

/-! # The one-hole residual with weighted kinetic energy

The masked trace solves the one-hole equation outside a ball about the centre, with a
bounded source. The weighted kinetic bound on patches then gives the local kinetic bound of
the trace, and with it the uniform bound for the residual. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier Transport FieldWeightedJets

namespace AnnularResidual

private theorem collar_data (Λ : Lattice) {d : ℝ} (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ, ∀ (l : ℕ) (hl : 1 ≤ l) (c : Phys) (n : ℕ),
      let S := Λ.supercell l hl
      let z := reducePosition S c
      let R := oneHolePhysRadius Λ d
      IsCollarMask S c R (max R (nuclearBoxConst Λ * (2*d))) M₁ M₂
        (oneHoleSmoothRep z (d/(l:ℝ)) n) (oneHoleSmoothDerivatives S n z (d/(l:ℝ))) := by
  obtain ⟨M₁, M₂, h₁, h₂, data⟩ := literal_collar Λ hd
  refine ⟨M₁, M₂, ?_⟩
  intro l hl c n S z R
  obtain ⟨off, bound⟩ := data l hl c n
  refine IsCollarMask.mono_out (r_out := nuclearBoxConst Λ * (2*d)) ?_ h₁ h₂ (le_max_right _ _)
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
      ∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) *
        ∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ j : Fin 3, ‖hardySectorGradient S
            (mult S (oneHoleSmoothRep z δ n) (columnSlice u k σ)) i j q‖ ^ 2)
        ∂fermionConfigMeasure S n) ≤ ENNReal.ofReal C) :
    weightedKineticEnergy S U v ≤ ENNReal.ofReal C := by
  rw [← same, weightedKineticEnergy]
  simp_rw [oneHoleSmoothMask_slice]
  exact bound

end AnnularResidual

open AnnularResidual

/-- On every patch of fixed radius, the count-weighted spectator kinetic energy of the masked trace
is bounded uniformly in the patch, supercell, ensemble and harmonic component. -/
theorem oneHole_patch_kinetic
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z)
    (hδ : 0 < δ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y : Phys),
        weightedKineticEnergy (Λ.supercell l hl) (torusBall (Λ.supercell l hl) y b)
          (oneHoleMaskedTrace E c Z δ k a) ≤ ENNReal.ofReal C := by
  have hR : 0 < oneHolePhysRadius Λ δ := oneHolePhysRadius_pos Λ hδ
  obtain ⟨e, he, pad, room, -⟩ := interior_width Λ hδ
  obtain ⟨_, _, _, _, Lj, _, _, _, _, _, jet⟩ := one_tag_trace_jet M c ρ_c Z e hc he k
  obtain ⟨CF, LF, hF, force⟩ := exterior_forcing M c ρ_c Z e hc he k
  obtain ⟨Lr, recover⟩ := recover_trace M c ρ_c Z hc he pad k
  obtain ⟨M₁, M₂, collar⟩ := collar_data Λ hδ
  obtain ⟨R, hR₀, patch⟩ := selected_patch_kinetic_le M
    (r_in := max (oneHolePhysRadius Λ δ) (nuclearBoxConst Λ * (2*δ))) (M₁ := M₁) (M₂ := M₂) hb hR
  obtain ⟨Cn, Ln, hn, count⟩ := oneHole_trace_count_moments
    M c ρ_c Z e hc he k R hR₀ 2
  obtain ⟨P, hP, Lp, patch⟩ := patch CF Cn hn
  refine ⟨P, hP, max (max Lp Ln) (max (max Lj LF) Lr), ?_⟩
  intro l hl hL E a y
  let u := oneHoleMaskedTrace E c Z e k a
  obtain ⟨-, dom, -⟩ := jet l hl (by omega) E a
  obtain ⟨F, cap, op, eq⟩ := force l hl (by omega) E a
  have weak : LocalHoleWeakEquation E c (nuclearBoxConst Λ * (2*e)) u F :=
    localHoleWeakEquation_of_ae_on_hole op.memH2 eq
  exact patch_of_mask _ _ (δ/(l:ℝ)) u _ (recover l hl (by omega) E a) P
    (patch l hl (by omega) E c y room _ _ (collar l hl c _) u F dom weak cap
      (count l hl (by omega) E a))

/-- The kinetic energy of the trace with mask width `δ / 4`, on the window of radius
`nuclearBoxConst Λ * (2 * δ)`, is bounded uniformly in the supercell. -/
theorem oneHole_residual_local_kinetic :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
        ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
          ∀ l (hl : 1 ≤ l), L₀ ≤ l →
            ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
              let S := Λ.supercell l hl
              let W := torusBall S c (nuclearBoxConst Λ * (2 * δ))
              let z := oneHoleMaskedTrace E c Z (δ / 4) k a
              columnKinetic S W z ≤ ENNReal.ofReal C := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨P, hP, L, patch⟩ := oneHole_patch_kinetic M c hc
    (show 0 < δ/4 by positivity) k one_pos
  exact ⟨_, L, by positivity, fun l hl hL E a =>
    columnKinetic_le_grid one_pos hP _ (patch l hl hL E a) c _⟩

end ThermalCrystals.Ground
