import ThermalCrystals.Ground.ShortTaylorField
import ThermalCrystals.Ground.PhysicalBound
import ThermalCrystals.Ground.SelectionTools

/-! One physical chart for the finite Taylor expansion on both retained tests. -/
noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
open private greenProjection_zero from ThermalCrystals.GreenLocalRepresentative
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- Shrink the physical chart once, before choosing the Green representatives.
The displacement in the pair kernel can be as large as twice the chart radius. -/
theorem expansion_chart {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ a > (0 : ℝ), ∃ CL ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ green : T.TestGreen,
      ∀ L : ℝ, 0 < L → L ≤ a →
        ‖toCoordCLM S(j)‖ * L < 1/2 ∧
        (∀ x ∈ ball (0 : Phys) L, ‖greenProjection S(j) x‖ ≤ s/(T.seq.size j : ℝ)) ∧
        (∀ y : Phys, ‖y‖ < L →
          ContDiffOn ℝ (m+1) (pairTaylorFn (S(j).lift (green j).value) (R-c+y)) (ball 0 L) ∧
          ∀ x ∈ ball (0 : Phys) L,
            ‖iteratedFDeriv ℝ (m+1) (pairTaylorFn (S(j).lift (green j).value) (R-c+y)) x‖ ≤ CL) := by
  have ne : R-c ≠ 0 := sub_ne_zero.mpr T.pair.ne_centre
  have sep : 0 < ‖R-c‖ := norm_pos_iff.mpr ne
  obtain ⟨N,CL,nn,bound⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ ne (m+1)
  refine ⟨min (‖R-c‖/4) (min s (1/2) / (‖toCoordCLM Λ‖ + 1)),
    lt_min (by positivity) (div_pos (lt_min hs (by norm_num)) (by positivity)),CL,nn,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop N] with j hj
  intro green L hL ha
  obtain ⟨rad,small⟩ := le_min_iff.mp ha
  have scale : ‖toCoordCLM Λ‖ * L < min s (1/2) := by
    rw [le_div_iff₀ (show 0 < ‖toCoordCLM Λ‖ + 1 by positivity)] at small
    linarith only [small,hL]
  refine ⟨?_,?_,?_⟩
  · have one : (1 : ℝ) ≤ T.seq.size j := by exact_mod_cast T.seq.size_pos j
    exact (toCoordCLM_supercell_mul_lt Λ _ (T.seq.size_pos j)
      (scale.trans_le (min_le_right _ _))).trans_le (div_le_self (by norm_num) one)
  · intro x hx
    have proj := dist_twoHoleProjection_le S(j) x 0
    rw [greenProjection_zero,dist_zero_right,dist_zero_right] at proj
    exact (proj.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le
      (norm_nonneg _))).trans (toCoordCLM_supercell_mul_lt Λ _ (T.seq.size_pos j)
        (scale.trans_le (min_le_left _ _))).le
  · intro y hy
    have fit : L + L ≤ ‖R-c‖/2 := by linarith only [rad]
    have d := bound _ (T.seq.size_pos j) hj (T.seq.ensemble j).cell.green_eq (green j)
      (m+1) (Nat.succ_pos _) le_rfl
    have smooth : ∀ w ∈ ball (R-c) (‖R-c‖/2),
        ContDiffAt ℝ (m+1) (S(j).lift (green j).value) w :=
      fun w hw => by exact_mod_cast (d w hw).1
    exact ⟨pairTaylor_contDiffOn (N := m) smooth fit hy, fun x hx =>
      pairTaylor_deriv_le (N := m) smooth (fun w hw => (d w hw).2) fit hy hx⟩

end ThermalCrystals.Ground.CFinalGDRetained
