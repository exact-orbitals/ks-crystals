module

public import ThermalCrystals.Ground.OneHoleJetIncrementSplitRep
public import ThermalCrystals.Ground.OneHoleJetIncrementDerivatives

/-! # The first-order bound on the smooth increment multiplier

On the observation ball of radius `r_obs / 2`, the smooth increment multiplier vanishes at the
centre and its first derivative is at most a constant times the field amplitude, by the
jets at order one. The mean value theorem then bounds the multiplier by a constant times
`‖x‖` times the field amplitude, wherever the smooth one-hole mask is nonzero.

* `oneHoleIncrementRep_le`: `|B(x, q)| ≤ K ‖x‖ 𝔐(q)` for `‖x‖ < r_obs / 2`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier

/-- **The first-order bound on the increment multiplier.** Under the hypotheses of
`oneHoleJet_increment_jets`, in all large cells and wherever the smooth one-hole mask at width `δ/l`
is nonzero, the smooth increment multiplier at displacement `x` with `‖x‖ < r_obs / 2` is at most
`K ‖x‖` times the field amplitude. -/
theorem oneHoleIncrementRep_le {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ}
    (hδ : 0 < δ) {d_c : ℝ} (sep : ∀ p, crystalNucleus M p = c ∨ d_c ≤ ‖c - crystalNucleus M p‖)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ d_c) :
    ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (_g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (q : SectorConfig (spectators M l)),
      oneHoleSmoothRep (reducePosition (Λ.supercell l hl) c) (δ / (l : ℝ))
        (spectators M l) q ≠ 0 →
      ∀ x : Phys, ‖x‖ < r_obs / 2 →
        |E.oneHoleIncrementRep η hη c x q| ≤
          K * ‖x‖ * E.oneHoleFieldFn η c r_obs (fun i => (q i).1) := by
  have hρ0 : 0 < ρ := hη.radius_pos
  obtain ⟨Lj, jets⟩ := oneHoleJet_increment_jets M c hδ sep η hη hr hfit hclear
  obtain ⟨Li, chart⟩ := oneHoleJet_clear_chart M c hδ sep hfit hclear
  obtain ⟨K, hK0, hK⟩ := jets 0
  refine ⟨max Lj Li, K, hK0, fun l hl hL E g q hq x hx => ?_⟩
  let S := Λ.supercell l hl
  have hLj : Lj ≤ l := (le_max_left _ _).trans hL
  have hLi : Li ≤ l := (le_max_right _ _).trans hL
  obtain ⟨hinj, clearE, clearN⟩ := chart l hl hLi q hq
  have hi : r_obs + ρ ≤ greenInjectivityRadius S := hinj.le
  have hρi : ρ < greenInjectivityRadius S := by linarith
  let f : Phys → ℝ := fun y => E.oneHoleIncrementRep η hη c y q
  have hfeq : ∀ y : Phys, ‖y‖ < r_obs + ρ →
      Filter.EventuallyEq (nhds y) f
        fun z => twoHoleOneTagIncrement M l hl g (reducePosition S c) z q := by
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    exact (oneHoleJet_increment_eq_regularTag M l hl E.cell.green_eq g η hη hρi
      (greenProjection S c) q hi (by linarith) clearE clearN z (mem_ball_zero_iff.mp hz)).symm
  have hsm : ContDiff ℝ ∞ f := E.contDiff_oneHoleIncrementRep η hη c q
  have hdiff : ∀ y ∈ ball (0 : Phys) (r_obs / 2), DifferentiableAt ℝ f y := fun y _ =>
    hsm.differentiable (by simp) y
  have hbound : ∀ y ∈ ball (0 : Phys) (r_obs / 2),
      ‖fderiv ℝ f y‖ ≤ K * E.oneHoleFieldFn η c r_obs (fun i => (q i).1) := by
    intro y hy
    have hy' : ‖y‖ < r_obs / 2 := mem_ball_zero_iff.mp hy
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ),
      ((hfeq y (by linarith)).iteratedFDeriv ℝ 1).eq_of_nhds]
    exact hK l hl hLj E g q hq y hy'
  have h0 : f 0 = 0 := by
    show E.oneHoleIncrementRep η hη c 0 q = 0
    rw [GroundCell.oneHoleIncrementRep_apply, sub_self]
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_ball 0 (r_obs / 2))
    (mem_ball_self (by linarith)) (mem_ball_zero_iff.mpr hx)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  calc |E.oneHoleIncrementRep η hη c x q| = |f x| := rfl
    _ ≤ K * E.oneHoleFieldFn η c r_obs (fun i => (q i).1) * ‖x‖ := hmvt
    _ = K * ‖x‖ * E.oneHoleFieldFn η c r_obs (fun i => (q i).1) := by ring

end ThermalCrystals.Ground
