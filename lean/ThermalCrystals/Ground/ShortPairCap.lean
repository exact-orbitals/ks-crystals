import ThermalCrystals.Ground.ShortTaylorField

noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- Uniform size and variation from the centre for the finite complex coefficients. -/
theorem lower_pair_cap (m : ℕ) (green : T.TestGreen) {φ : ℕ → ℕ} (mono : StrictMono φ)
    {L : ℝ} (hL : 0 < L) (cut : L < ‖R-c‖ / 2) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ∀ ι : Fin j → Fin 3, ∀ y : Phys, ‖y‖ ≤ L →
        let g := fun w => (pairCoeff (S(φ n).lift (green (φ n)).value) (R-c) w j ι : ℂ)
        ‖g y‖ ≤ B ∧ ‖g y - g 0‖ ≤ B * ‖y‖ := by
  obtain ⟨B,nn,bound⟩ := T.lower_pair_bounds m green mono cut
  refine ⟨B,nn,?_⟩
  filter_upwards [bound] with n hn
  intro j h1 hq ι y hy
  obtain ⟨cap,lip⟩ := hn j h1 hq ι y hy
  have step := lip 0 (by simpa using hL.le)
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_zero] using
    And.intro cap step

end ThermalCrystals.Ground.CFinalGDRetained
