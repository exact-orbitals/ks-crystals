import ThermalCrystals.Ground.OneHoleJetLiftTwo
import ThermalCrystals.Ground.SobolevJetNative

/-! # Degree zero of the weighted first lift -/

noncomputable section
open MeasureTheory Metric Set
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic

set_option maxHeartbeats 800000 in
/-- The degree-zero instance of the frozen first lift. The H² extraction
already pays the chart weights through the physical moment theorem. The
supplied moment premise may therefore have order zero. -/
theorem oneHole_weighted_first_lift_zero :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (p q : ℕ), ∃ A : ℕ,
      ∀ (r_obs ρ : ℝ) (η : NeutralSmear) (hη : GreenSmear ρ η.profile),
        0 < r_obs → ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ → r_obs + 2 * ρ ≤ 4 * ρ_c →
        oneHoleChartMoments M c δ r_obs η A →
        ∃ (r_lift C : ℝ) (L₀ : ℕ), 0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * 0 + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
            let W := E.oneHoleWeightRep η hη c r_obs (p : ℝ) (q : ℝ)
            ∃ J : List (Fin (2 * 0 + 3)) → PartialWaveSpace 0 → ColumnSpace S n,
              IsHilbertSobolevJet (0 + 2) J ∧ hilbertJetNormSq J (0 + 2) ≤ C ∧
              ∀ᵐ X ∂(volume : Measure (PartialWaveSpace 0)), X ∈ ball 0 r_lift →
                J [] X = columnMult S W (b (oneHoleLiftedProfile E c Z 0 a X)) := by
  intro Λ M c ρ_c Z δ hc hδ p q
  refine ⟨0,?_⟩
  intro r_obs ρ η hη hr hfit hclear _
  obtain ⟨r,C,L,hr₀,hrc,hC,rows⟩ :=
    oneHole_lift_weighted_two M c hc hδ η hη hr hfit hclear 0 p q
  refine ⟨r,C,L,hr₀,hrc,hC,?_⟩
  intro l hl hl₀ E a
  obtain ⟨J,jet,cost,read⟩ := rows l hl hl₀ E a
  refine ⟨J,?_,cost,read⟩
  exact IsHilbertSobolevJet.native jet

end ThermalCrystals.Ground
