import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierCaller

/-! # Simultaneous physical induction including the empty word

One positive radius works for every order. The bounds and minimum
cell may depend on the order, weights and chosen cutoff. Each call
of the successor uses the inherited value and loss at the same R.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)

theorem oneHole_carrier_induction {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ρ_c ∧ a ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ a → ∀ s : ℕ, 1 ≤ s → OneHoleCarrierAt M c δ Z R r_obs η hη s := by
  obtain ⟨a,ha,ac,ao,base⟩ := oneHole_carrier_base M c hc hδ η hη hr hfit hclear
  obtain ⟨b,hb,_,_,step⟩ := oneHole_carrier_step M c hc hδ η hη hr hfit hclear
  refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans ac,(min_le_left _ _).trans ao,?_⟩
  intro R hR le s hs
  obtain ⟨ra,rb⟩ := le_min_iff.mp le
  cases s with
  | zero => omega
  | succ s =>
    clear hs
    induction s with
    | zero => exact base R hR ra
    | succ s ih =>
      intro p q m
      obtain ⟨val,loss⟩ := oneHole_carrier_successor_inputs ih hR (Nat.succ_pos s) p q m
      exact step R hR rb (s+1+1) p q m val loss

end ThermalCrystals.Ground
