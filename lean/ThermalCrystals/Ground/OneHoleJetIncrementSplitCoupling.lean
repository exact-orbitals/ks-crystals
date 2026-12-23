module

public import ThermalCrystals.Ground.OneHoleJetIncrementSplitAngular
public import ThermalCrystals.Ground.OneHoleJetSphereCoupling

/-! For degrees d < k, the coupling of the smooth residual increment on a sphere of radius r is
bounded by r^(k-d) times the field amplitude on the mask support. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier

/-- **The lower-degree coupling bound.** Under the hypotheses of `oneHoleJet_increment_jets`, for
`d < k` and `0 < r < r_obs / 2`, the coupling of the smooth increment rep acting on any masked
column is at most `K r^{k−d}` times the field-weighted masked column. -/
theorem oneHoleIncrement_coupling_le
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) {d_c : ℝ}
    (sep : ∀ p, crystalNucleus M p = c ∨ d_c ≤ ‖c - crystalNucleus M p‖)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ d_c) :
    ∃ L₀ : ℕ, ∀ d k : ℕ, d < k → ∃ K ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (_g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (a : Fin (2 * k + 1)) (i : Fin (2 * d + 1)) {r : ℝ}, 0 < r → r < r_obs / 2 →
        ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
          let s := oneHoleSmoothRep (reducePosition (Λ.supercell l hl) c) (δ / (l : ℝ)) (spectators M l)
          ‖columnMult (Λ.supercell l hl)
              (∫ θ : sphere (0 : Phys) 1, (Yk ⟨k, a⟩ θ * Yk ⟨d, i⟩ θ) •
                E.oneHoleIncrementRep η hη c (r • (θ : Phys)) ∂sphMeasure)
              (columnMult (Λ.supercell l hl) s v)‖ ≤
            K * r ^ (k - d) * ‖columnMult (Λ.supercell l hl) (E.oneHoleWeightRep η hη c r_obs 1 0)
              (columnMult (Λ.supercell l hl) s v)‖ := by
  have hρ0 : 0 < ρ := hη.radius_pos
  obtain ⟨Lj, jets⟩ := oneHoleJet_increment_jets M c hδ sep η hη hr hfit hclear
  obtain ⟨Li, chart⟩ := oneHoleJet_clear_chart M c hδ sep hfit hclear
  refine ⟨max Lj Li, fun d k hdk => ?_⟩
  obtain ⟨K, hK0, hK⟩ := jets (k - d - 1)
  have hkd : k - d - 1 + 1 = k - d := by omega
  refine ⟨K, hK0, fun l hl hL E g a i r hr0 hrr v => ?_⟩
  intro s
  let S := Λ.supercell l hl
  let n := spectators M l
  have hLj : Lj ≤ l := (le_max_left _ _).trans hL
  have hLi : Li ≤ l := (le_max_right _ _).trans hL
  have hGc : Continuous (fun θ : sphere (0 : Phys) 1 => E.oneHoleIncrementRep η hη c (r • (θ : Phys))) :=
    (E.continuous_oneHoleIncrementRep η hη c).comp (continuous_subtype_val.const_smul r)
  have hint := integrable_Yk_mul_Yk_smul_rep ⟨k, a⟩ ⟨d, i⟩ hGc
  apply norm_columnMult_dominated
  intro q hq
  -- the increment rep agrees with the one-tag increment near every point of the ball
  obtain ⟨hinj, clearE, clearN⟩ := chart l hl hLi q hq
  have hi : r_obs + ρ ≤ greenInjectivityRadius S := hinj.le
  have hρi : ρ < greenInjectivityRadius S := by linarith
  let f : Phys → ℝ := fun x => E.oneHoleIncrementRep η hη c x q
  have hfeq : ∀ x : Phys, ‖x‖ < r_obs + ρ →
      Filter.EventuallyEq (nhds x) f fun y => twoHoleOneTagIncrement M l hl g (reducePosition S c) y q := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact (oneHoleJet_increment_eq_regularTag M l hl E.cell.green_eq g η hη hρi
      (greenProjection S c) q hi (by linarith) clearE clearN y (mem_ball_zero_iff.mp hy)).symm
  have hb : ∀ x ∈ ball (0 : Phys) (r_obs / 2),
      ‖iteratedFDeriv ℝ (k - d) f x‖ ≤ K * E.oneHoleFieldFn η c r_obs (fun j => (q j).1) := by
    intro x hx
    have hx' : ‖x‖ < r_obs / 2 := mem_ball_zero_iff.mp hx
    rw [((hfeq x (by linarith)).iteratedFDeriv ℝ (k - d)).eq_of_nhds, ← hkd]
    exact hK l hl hLj E g q hq x hx'
  have hf : ContDiffOn ℝ ((k - d : ℕ) : WithTop ℕ∞) f (ball 0 (r_obs / 2)) :=
    ((E.contDiff_oneHoleIncrementRep η hη c q).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hc := sphere_coupling_taylor_le hdk hf hb a i hr0 hrr
  -- evaluate the rep integral at q
  have hev : (∫ θ : sphere (0 : Phys) 1, (Yk ⟨k, a⟩ θ * Yk ⟨d, i⟩ θ) •
      E.oneHoleIncrementRep η hη c (r • (θ : Phys)) ∂sphMeasure) q =
      ∫ θ : sphere (0 : Phys) 1, Yk ⟨k, a⟩ θ * Yk ⟨d, i⟩ θ * f (r • (θ : Phys)) ∂sphMeasure := by
    rw [integral_rep_apply hint q]
    rfl
  have hW : |E.oneHoleWeightRep η hη c r_obs 1 0 q| = E.oneHoleFieldFn η c r_obs (fun j => (q j).1) := by
    rw [GroundCell.oneHoleWeightRep_apply, Real.rpow_one, Real.rpow_zero, mul_one,
      abs_of_pos (zero_lt_one.trans_le (E.one_le_oneHoleFieldFn η c r_obs _))]
  rw [hev, hW]
  calc _ ≤ K * E.oneHoleFieldFn η c r_obs (fun j => (q j).1) * r ^ (k - d) := hc
    _ = K * r ^ (k - d) * E.oneHoleFieldFn η c r_obs (fun j => (q j).1) := by ring

end ThermalCrystals.Ground
