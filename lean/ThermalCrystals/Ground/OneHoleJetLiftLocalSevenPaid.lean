import ThermalCrystals.Ground.OneHoleJetLiftLocalSevenStep
import ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorSymbol
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordCommutator
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailFour
import ThermalCrystals.Ground.OneHoleJetLiftModeTop
import ThermalCrystals.Ground.OneHoleJetLiftLocalCubicInputs
import ThermalCrystals.Ground.OneHoleJetLiftFifthPaid

/-! # The seventh lifted graph for the physical degree-four mode

The lower sixth graph uses count q+1 and gate exponent m+7. It
requires only five source derivatives on that gate. The upper graph
uses six derivatives at m+8. Both graphs use the original ball.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private radial_above from ThermalCrystals.Ground.OneHoleJetLiftLocalSevenStep
attribute [local instance] InnerProductSpace.complexToReal

private theorem fifth_at {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (d p q m : ℕ), 2 ≤ d →
      OneHoleGraphsAt M c δ Z R r_obs η hη d 5 p q (m+6) := by
  refine Classical.byContradiction fun hne1 => ?_
  obtain ⟨r,h,sc,so,fifth⟩ := oneHole_lift_fifth_paid M c hc hδ η hη hr hfit hclear
  apply hne1
  refine ⟨r,h,sc,so,?_⟩
  intro R hR le d p q m hd shift φ inside
  refine Classical.byContradiction fun hne2 => ?_
  obtain ⟨ψ,outer,flat,radψ⟩ := radial_above hR φ inside
  obtain ⟨ξ,wide,high,radξ⟩ := radial_above hR ψ outer
  obtain ⟨ζ,far,top,_⟩ := radial_above hR ξ wide
  obtain ⟨A,hζ⟩ := oneHole_regular_cut_exists ζ
  obtain ⟨B,hξ⟩ := oneHole_regular_cut_exists ξ
  obtain ⟨C,hψ⟩ := oneHole_regular_cut_exists ψ
  obtain ⟨T,hφ,h₆⟩ := oneHole_six_cut_exists φ
  apply hne2
  let D := max (max A B) (max C T)
  have aD : A ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have bD : B ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have cD : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have tD : T ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine Classical.byContradiction fun hne3 => ?_
  obtain ⟨U,L,hU,paid⟩ := fifth R hR le shift D d p q m hd
  apply hne3
  refine ⟨U,L,hU,?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode
  exact paid l hl hL E g Q a χ w F mode ζ ξ ψ φ far wide outer inside top high flat radξ radψ
    (oneHole_regular_cut_mono hζ aD) (oneHole_regular_cut_mono hξ bD)
    (oneHole_regular_cut_mono hψ cD) (oneHole_regular_cut_mono hφ tD)
    (fun j => oneHole_regular_cut_mono (h₆ j) tD)

end ThermalCrystals.Ground
