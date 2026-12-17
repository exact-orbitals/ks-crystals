import ThermalCrystals.Ground.TwoHoleLiftStatements

/-! # Shared first-level interfaces for 2G and the receiver -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- The G1 conjunct of `twoHole_lifted_sources_2G_statement`, with its original
quantifier prefix and all four first-level weights through mask rung three. -/
def twoHole_lifted_sources_G1_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (m₀ : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
        ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r_obs : ℝ, 0 < r_obs ∧
        ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
          ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
              (hN : 2 ≤ M.q * l ^ 3),
              let S := Λ.supercell l hl
              let K := ColumnSpace' S (M.q * l ^ 3 - 2)
              ∃ g : GreenLocalRepresentative S E.cell.green,
                ∀ (k : ℕ), k ≤ m₀ → ∀ (a : Fin (2 * k + 1)),
                  -- (G1): weighted first-level source regularity H_X^{k+1} H_y^2(K)
                  (∀ (w : TwoHoleWeightW1) (i : ℕ), i ≤ 3 →
                    let J_i := E.twoHoleDepthSmoothMask c R δ i
                    let W := E.twoHoleWeightW1Mul η c R Z ζ (r_obs + ρ) w
                    ∃ J_G1 : List (Fin (2 * k + 3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
                      IsMixedSobolevJet (k + 1) 2 J_G1 ∧
                      mixedJetNormSq J_G1 (k + 1) 2 ≤ C ^ 2 ∧
                      (∃ profile : ℝ × Phys → K,
                        ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                          J_G1 [] [] z = profile (‖z.1‖, z.2)) ∧
                      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                        z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                          J_G1 [] [] z =
                            J_i (W (E.twoHoleLiftedSource hN g c R Z ζ (δ / 2) k a z))))

/-- The shared first lift level. The lower-mode estimate holds on a product
chart for the padded mask `J₁` (depth rung two), including `W = 𝔐`.
This is the `H_X^{d+3} H_y²(K)` part of the weighted first-jet bound. It does not require the second
source level or assert the additional transverse and form-domain estimates
in that bound. The uniform claim includes degree `m₀` for its consumer. -/
def twoHole_firstLiftLevel_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (m₀ : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
        ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r_obs : ℝ, 0 < r_obs ∧
        ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
          ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
              (hN : 2 ≤ M.q * l ^ 3),
              let S := Λ.supercell l hl
              let K := ColumnSpace' S (M.q * l ^ 3 - 2)
              let J₁ := E.twoHolePhysicalSmoothMask c R (2 * δ)
              ∀ (d : ℕ), d ≤ m₀ → ∀ (a : Fin (2 * d + 1)),
                ∀ w : TwoHoleWeightW1,
                  let W := E.twoHoleWeightW1Mul η c R Z ζ (r_obs + ρ) w
                  ∃ J_K : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K,
                    IsMixedSobolevJet (d + 3) 2 J_K ∧
                    mixedJetNormSq J_K (d + 3) 2 ≤ C ^ 2 ∧
                    (∃ profile : ℝ × Phys → K,
                      ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
                        J_K [] [] z = profile (‖z.1‖, z.2)) ∧
                    (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
                      z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                        J_K [] [] z = J₁ (W (E.twoHoleLiftedMode hN c R Z ζ d a z)))

end ThermalCrystals.Ground
