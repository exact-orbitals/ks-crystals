module

public import ThermalCrystals.Ground.LowerTracesSecondElectron
public import ThermalCrystals.Ground.AxisSelection
public import ThermalCrystals.Ground.LeadingTraceNonzero

/-! # The vector that sees the contact

If the contact does not tend to zero, then on a subsequence one component of the leading trace,
multiplied by the Hessian of the pair potential, is bounded below, while the traces of lower degree
tend to zero uniformly near the second nucleus. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Topology

namespace ThermalCrystals.Ground.RetainedSequence
open Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : RetainedSequence M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- On a subsequence one component `(b, i)` of `twoHoleNormingVector` is bounded below by a fixed
`ε > 0`, and the traces of degree at most `q` tend to zero uniformly on a fixed ball. -/
theorem retained_extraction :
    ∃ sMax > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ sMax →
      ∀ green : ∀ j, GreenLocalRepresentative (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
        (T.seq.ensemble j).cell.green,
      ∃ ρ > (0 : ℝ), ∃ b : Fin (2*T.q+1), ∃ i : Fin 3, ∃ ε > (0 : ℝ),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ n, ε ≤ ‖(T.seq.ensemble (φ n)).twoHoleSmoothMask c R (32*s)
          ((T.seq.ensemble (φ n)).twoHoleNormingVector (T.two (φ n)) (green (φ n)) c R Z
            (M.charge T.p.1) s T.q b i)‖) ∧
        ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
          let E := T.seq.ensemble (φ n)
          let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
          ‖E.twoHoleSmoothMask c R (2*s) V‖ ≤ η ∧
          ‖E.twoHoleSmoothMask c R (8*s) V‖ ≤ η := by
  obtain ⟨sMax, hmax, axis⟩ := T.axis_not_tendsto_of_nuclearJet
  refine ⟨sMax, hmax, ?_⟩
  intro s hs hsMax green
  obtain ⟨ρ, hρ, low⟩ := lower_traces_tendsto_zero T.seq T.two c T.p
    T.centre T.ne_centre (T.q+1) T.lower hs
  obtain ⟨b, i, ε, hε, lead⟩ := T.leadingTrace_ne_zero_frequently s (axis s hs hsMax) green
  obtain ⟨φ, mono, detect⟩ := extraction_of_frequently_atTop lead
  refine ⟨ρ, hρ, b, i, ε, hε, φ, mono, detect, ?_⟩
  intro η hη
  filter_upwards [mono.tendsto_atTop.eventually (low η hη)] with n hn
  intro d hd a y hy
  exact hn ⟨d, Nat.lt_succ_of_le hd⟩ a y hy

end ThermalCrystals.Ground.RetainedSequence
