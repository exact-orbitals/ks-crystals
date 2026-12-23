module

public import ThermalCrystals.Ground.OneTagTrace

/-! # The weighted lift of the one-tag column

The masked lifted profile of the one-tag column with one power of the field weight has a jet with a
uniform bound (`exists_weighted_lift`). The chain of masks keeps one power of the weight at its last
mask (`exists_weighted_one_tag_system`), and the count weight of that mask is at least one. The
increment of the residual at a degree uses this bound at the lower degrees. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier OneHoleJetTop

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l
variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (r_obs : ℝ)

/-- A bounded multiple of the weighted mask has the field weight only. -/
private theorem field_mask (w : ℝ) (v : ColumnSpace S n) :
    symbolColumnMult S (E.oneHoleWeightRep η hη c r_obs 0 (-1))
        (symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w 1) v) =
      columnMult S (E.oneHoleWeightRep η hη c r_obs 1 0)
        (oneHoleSmoothMask S n (reducePosition S c) w v) := by
  rw [← symbolColumnMult_mul, symbolColumnMult_apply, oneHoleSmoothMask_eq_columnMult, ← columnMult_symbol_mul]
  congr 1
  ext q
  have h := E.oneHoleWeightRep_mul η hη c r_obs 0 (-1) 1 1 q
  rw [zero_add, neg_add_cancel] at h
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, oneTagWeightedMask_apply, ← h]
  ring

private theorem norm_field_mask_le :
    ‖symbolColumnMult S (E.oneHoleWeightRep η hη c r_obs 0 (-1))‖ ≤ 1 := by
  refine norm_symbolColumnMult_le zero_le_one fun q => ?_
  have h := E.oneHoleWeightRep_mono η hη c r_obs le_rfl (show (-1:ℝ) ≤ 0 by norm_num) q (p := 0)
  rw [E.oneHoleWeightRep_zero, ContinuousMap.one_apply] at h
  exact (abs_of_nonneg h.1).trans_le h.2

end GroundCell

/-- **The weighted lift of the one-tag column**, with a radius and a bound that do not depend on the
cell. The observation data and the starting mass are given at a small width. -/
theorem exists_weighted_lift {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (d : ℕ) {η : NeutralSmear} {r_obs ρ μ : ℝ}
    (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (fit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ / 2 ^ (d + 6) / 8)
    (clear : r_obs + 2 * ρ ≤ 4 * ρ_c) (hμ : 0 < μ) (small : 2 * μ ≤ δ / 2 ^ (d + 6))
    (moments : oneHoleChartMoments M c μ r_obs η) :
    ∃ (r C : ℝ) (L₀ : ℕ), 0 < r ∧ 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2 * d + 1)),
        let S := Λ.supercell l hl
        let n := spectators M l
        ∃ J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → ColumnSpace S n,
          IsHilbertSobolevJet (d + 2) J ∧ hilbertJetNormSq J (d + 2) ≤ C ∧
            ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), X ∈ ball 0 r →
              J [] X = columnMult S (E.oneHoleWeightRep η hη c r_obs 1 0)
                (oneHoleSmoothMask S n (reducePosition S c) (δ / l)
                  (oneHoleLiftedProfile E c Z d a X)) := by
  obtain ⟨r, r0, r1, -, κ, C₁, C, B, C_H, hC₁, hC, -, L₀, system⟩ :=
    exists_weighted_one_tag_system M c hc hδ (d + 6) (2 * d + 5) 1 hη hr fit clear hμ small moments
  obtain ⟨s, s0, -, A, -, jet⟩ := exists_one_tag_jet d r0 r1 κ C₁ C B Z hC₁ hC
  refine ⟨s, A ^ 2, L₀, s0, sq_nonneg A, fun l hl large E a => ?_⟩
  obtain ⟨g, width, shift, Q, -, -, ⟨sys⟩⟩ := system l hl large E
  have := ColumnRegularity.TransverseDomain.separable_of_embedding Q.evaluation
    (NormingFormRealization.evaluation_injective Q)
  obtain ⟨J, V, h⟩ := jet sys a
  have map := h.jet.of_real.map_clm (symbolColumnMult _ (E.oneHoleWeightRep η hη c r_obs 0 (-1)))
  refine ⟨_, ⟨fun w (hw : w.length ≤ d + 2) => map.memLp w (by omega),
    fun w (hw : w.length < d + 2) => map.weak w (by omega)⟩,
    ?_, ?_⟩
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega :
      d + 2 + 1 ≤ d + 4 + 1)) fun k _ _ => hardyJetIntegral_nonneg _ k []).trans
        ((hilbertJetNormSq_map_clm_le h.jet.of_real _).trans ((mul_le_of_le_one_left
          (hilbertJetNormSq_nonneg J _) (pow_le_one₀ (norm_nonneg _)
            (E.norm_field_mask_le η hη c r_obs))).trans h.bound))
  · filter_upwards [E.jet_value c (b := columnMultCLM _ _ _) s0 h] with X value hX
    rw [value hX, ← E.field_mask η hη c r_obs, Nat.cast_one]
    rfl

end ThermalCrystals.Ground
