import ThermalCrystals.Ground.OneHoleJetLiftLowerPrice

/-! # Mixed increment symbols at any fixed order on the original masks

One common cell threshold suffices for every finite order. The bound may
depend on order. The multiplier always spends one reciprocal field weight.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
open private reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic
attribute [local instance] InnerProductSpace.complexToReal

/-- All Cartesian words through any given order use only the original
field at the prescribed smear, centre and observation radius. -/
theorem oneHole_lower_word_budget {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ L : ℕ, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let a := δ / 2 / (l : ℝ)
        let K := (gateCLM S n (oneHoleSmoothRep z a n *
          E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
        ∀ w : List (Fin 3), w.length ≤ k → ∀ x ∈ ball (0 : Phys) (r_obs/4),
          ∀ v : ColumnSpace S n, ‖K (columnMult S (E.oneHoleLowerWord η hη c w x) v)‖ ≤ C * ‖v‖ := by
  obtain ⟨L,pay⟩ := oneHole_lower_word_half M c hc hδ η hη hr hfit hclear
  refine ⟨L,fun k => ?_⟩
  obtain ⟨C,hC,bound⟩ := pay k
  refine ⟨C,hC,?_⟩
  intro l hl hL E S n z a K w len x memx y
  exact reciprocal_bound E η hη c r_obs z a (E.oneHoleLowerWord η hη c w x) hC
    (fun q hq => bound l hl hL E q hq x (mem_ball_zero_iff.mp memx) w len) y

end ThermalCrystals.Ground
