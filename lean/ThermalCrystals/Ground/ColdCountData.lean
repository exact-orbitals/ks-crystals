import ThermalCrystals.Ground.ColdSignedGain
import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff

/-! # Nested cutoffs for the two X gains

Choose the domain and both X cutoffs before the cell. The two
measurements use the same Y cutoff.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity ShellRates

/-- The raw state uses ξ and η. Only the narrower X cutoff χ enters
the commutator. Both final cutoffs equal one on the common chart. -/
structure CountWindows (L : ℝ) (n : ℕ := 3) where
  positive : 0 < L
  domain : Set (Space n)
  isOpen : IsOpen domain
  χ : Cutoff n
  ξ : Cutoff n
  η : Cutoff 3
  inside : tsupport (⇑χ) ⊆ domain
  flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1
  x_one : ∀ x ∈ ball (0 : Space n) L, χ x = 1
  y_one : ∀ y ∈ ball (0 : Phys) L, η y = 1

/-- Enlarge the X test domain while keeping the final cutoffs. -/
def CountWindows.padX {n : ℕ} {p : ℝ} (win : CountWindows p n) (ξ : Cutoff n) (r : ℝ)
    (sub : tsupport (⇑win.ξ) ⊆ ball 0 r) (flat : ∀ x ∈ ball (0 : Space n) r, ξ x = 1) :
    CountWindows p n :=
  let inside : tsupport (⇑win.χ) ⊆ ball 0 r := fun {x} h =>
    sub (subset_tsupport _ (by rw [Function.mem_support, win.flat x h]; exact one_ne_zero))
  { win with
    domain := ball 0 r
    isOpen := isOpen_ball
    ξ := ξ
    inside := inside
    flat := fun x h => flat x (inside h) }

/-- Use the same radial profile on X and Y. Only X needs a wider cutoff. -/
theorem paddedWindows {L b : ℝ} (hL : 0 < L) (small : 4 * L ≤ b) (n : ℕ := 3) :
    ∃ win : CountWindows L n, win.domain ⊆ ball (0 : Space n) b ∧
      tsupport (⇑win.ξ) ⊆ ball 0 b ∧ tsupport (⇑win.η) ⊆ ball 0 b ∧
      ∀ x ∈ win.domain, win.ξ x = 1 := by
  have narrow : L < 3 * L / 2 := by linarith
  have positive : 0 < 2 * L := by positivity
  have wide : 2 * L < 3 * L := by linarith
  let χ (m : ℕ) : Cutoff m := ⟨radialCutoff hL narrow, radialCutoff_contDiff hL narrow,
    radialCutoff_hasCompactSupport hL narrow, fun _ _ => trivial⟩
  let ξ : Cutoff n := ⟨radialCutoff positive wide, radialCutoff_contDiff positive wide,
    radialCutoff_hasCompactSupport positive wide, fun _ _ => trivial⟩
  have inside (m : ℕ) : tsupport (⇑(χ m)) ⊆ ball (0 : Space m) (2 * L) :=
    (radialCutoff_tsupport (n := m) hL narrow).trans (closedBall_subset_ball (by linarith))
  have flat : ∀ x ∈ ball (0 : Space n) (2 * L), ξ x = 1 :=
    fun _ hx => radialCutoff_eq_one positive wide (mem_ball_zero_iff.mp hx).le
  have one (m : ℕ) : ∀ x ∈ ball (0 : Space m) L, χ m x = 1 :=
    fun _ hx => radialCutoff_eq_one hL narrow (mem_ball_zero_iff.mp hx).le
  have inner : 2 * L ≤ b := by linarith
  refine ⟨⟨hL, ball 0 (2 * L), isOpen_ball, χ n, ξ, χ 3, inside n,
    fun x hx => flat x (inside n hx), one n, one 3⟩,
    ball_subset_ball inner, ?_, (inside 3).trans (ball_subset_ball inner), flat⟩
  exact (radialCutoff_tsupport (n := n) positive wide).trans (closedBall_subset_ball (by linarith))

end ThermalCrystals.Ground.ColdGain
