import ThermalCrystals.Ground.LowerKLocal
import ThermalCrystals.Ground.AxisSelectionLocal
import ThermalCrystals.Ground.LeadingLocal

/-! Retained leading channel and uniform lower K data on the same subsequence. -/
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The original retained sequence at one scale. The caller supplies a single
Green family. The observation radius is fixed before the subsequence and tolerance. -/
theorem retained_extraction (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement) :
    ∃ sMax > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ sMax →
      ∀ green : ∀ j, GreenLocalRepresentative (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
        (T.seq.ensemble j).cell.green,
      ∃ ρ > (0 : ℝ), ∃ b : Fin (2*T.q+1), ∃ i : Fin 3, ∃ ε > (0 : ℝ),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ n, ε ≤ ‖(T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (32*s)
          ((T.seq.ensemble (φ n)).twoHoleNormingVector (T.two (φ n)) (green (φ n)) c R Z
            (M.charge T.p.1) s T.q b i)‖) ∧
        ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
          let E := T.seq.ensemble (φ n)
          let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
          ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
          ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η := by
  obtain ⟨sMax, hmax, axis⟩ := T.axis_not_tendsto_of_nuclearJet jet h4
  refine ⟨sMax, hmax, ?_⟩
  intro s hs hsMax green
  obtain ⟨ρ, hρ, low⟩ := cfinalGD_joint_lowerK_of_nuclearJet jet h4 T.seq T.two c T.p
    T.centre T.pair (T.q+1) T.lower hs
  obtain ⟨b, i, ε, hε, lead⟩ := T.leading s (axis s hs hsMax) green
  obtain ⟨φ, mono, detect⟩ := extraction_of_frequently_atTop lead
  refine ⟨ρ, hρ, b, i, ε, hε, φ, mono, detect, ?_⟩
  intro η hη
  filter_upwards [mono.tendsto_atTop.eventually (low η hη)] with n hn
  intro d hd a y hy
  exact hn ⟨d, Nat.lt_succ_of_le hd⟩ a y hy

end ThermalCrystals.Ground.CFinalGDRetained
