import ThermalCrystals.Ground.PhysicalConormalFamily
import ThermalCrystals.Ground.PhysicalConormalRestrict
import ThermalCrystals.Ground.GenericMultiplierSiteCharge
import ThermalCrystals.Ground.NormingExteriorForm

/-! Preserve the witnesses of the physical chart construction at
the finest required pad width. The statement form has a single
shift and a single carrier independent of pad depth. -/

noncomputable section

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic LiftRegularity ColumnEngine TransverseDomain

private theorem physical_fine_width_le {δ : ℝ} (hd : 0 < δ) (i top : ℕ) :
    (8*(δ / (2:ℝ)^i))/(2:ℝ)^top/16 ≤ δ := by
  have small (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : x/(2:ℝ)^n ≤ x :=
    div_le_self hx (one_le_pow₀ (by norm_num))
  have a := small δ hd.le i
  have b := small (8*(δ / (2:ℝ)^i)) (by positivity) top
  linarith

/-- Select Qs before i and top. On each fine Q, keep the joint fields,
matrix, profile and chart together. Use Δ = Cs for the statement lift. -/
theorem physical_joint_profiles {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ Cs ≥ (0:ℝ), ∃ Ls : ℕ,
      (∀ l (hl : 1 ≤ l), Ls ≤ l → ∀ (Γ : GroundCell M l hl) {n : ℕ}
        (hN : M.q*l^3 = n+2) (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
        Nonempty (Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) ((δ/2)/(l:ℝ)) Cs)) ∧
      ∀ i top : ℕ,
      let δg := δ/(2:ℝ)^i
      let δf := ((8*δg)/(2:ℝ)^top)/16
      ∃ a > (0:ℝ), ∃ b > (0:ℝ), b ≤ a ∧ ∃ r > (0:ℝ), r ≤ b/2 ∧
      ∃ Cf ≥ (0:ℝ), Cs-Cf ≤ Cs ∧ ∃ D : ℝ, ∃ hD : 1 ≤ D, ∃ K B : ℕ → ℝ,
      (∀ j, 0 ≤ K j) ∧ (∀ j, 0 ≤ B j) ∧ ∃ L ≥ Ls,
      ∀ l (hl : 1 ≤ l), L ≤ l → ∀ (Γ : GroundCell M l hl) {n : ℕ}
        (hN : M.q*l^3 = n+2) (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
      let S := Λ.supercell l hl
      let X := greenProjection S c
      let Y := greenProjection S R
      ∃ Q : Γ.NormingExteriorForm hN gr X Y (δf/(l:ℝ)) Cf,
        Nonempty (PhysicalSecondTagFields Q a D K) ∧ Nonempty (FullSpectatorFields Q b K) ∧
        JointPotentialMatrix Q b ∧ HasPhysicalConormalCharts Q b r D hD K B := by
  obtain ⟨δs, hs, select⟩ := exists_physical_normingExteriorForm M ne
  obtain ⟨δc, hc, pick⟩ := exists_physical_conormal_chart_data M ne
  refine ⟨min δs δc, lt_min hs hc, ?_⟩
  intro δ hd small
  obtain ⟨Cs, hCs, Ls, statement⟩ :=
    select (δ/2) (by positivity) ((show δ/2 ≤ δ by linarith).trans (small.trans (min_le_left _ _)))
  refine ⟨Cs, hCs, Ls, statement, ?_⟩
  intro i top δg δf
  have hf : 0 < δf := by unfold δf δg; positivity
  have fine := (physical_fine_width_le hd i top).trans (small.trans (min_le_right _ _))
  obtain ⟨a, ha, b, hb, ba, r, hr, _, Cf, hCf, D, hD, K, B, nn, bn, L, cells⟩ :=
    pick δf hf fine
  refine ⟨a, ha, b, hb, ba, min r (b/2), lt_min hr (half_pos hb), min_le_right _ _,
    Cf, hCf, sub_le_self _ hCf, D, hD, K, B, nn, bn, max Ls L, le_max_left _ _, ?_⟩
  intro l hl large Γ n hN gr S X Y
  obtain ⟨Q, ⟨F⟩, mat, charts⟩ := cells l hl ((le_max_right ..).trans large) Γ hN gr
  exact ⟨Q, ⟨F⟩, ⟨F.fullFields mat hb ba nn⟩, mat, charts.shrink (min_le_left _ _)⟩

/-- Cell charges for the fixed physical energy budgets. -/
theorem physical_joint_charges {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (X Y : Cell) (C : ℝ) :
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    0 ≤ Z ∧ Z ≤ (M.q:ℝ) ∧ 0 ≤ ζ ∧ ζ ≤ (M.q:ℝ) ∧ C+ζ^2/2 ≤ C+(M.q:ℝ)^2/2 := by
  intro Z ζ
  have hz : 0 ≤ ζ := twoHoleSiteCharge_nonneg ..
  have cap : ζ ≤ (M.q:ℝ) := twoHoleSiteCharge_le_q M l hl Y
  exact ⟨twoHoleSiteCharge_nonneg .., twoHoleSiteCharge_le_q M l hl X, hz, cap,
    add_le_add le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz cap 2) zero_le_two)⟩

end ThermalCrystals.Ground.GroundCell
