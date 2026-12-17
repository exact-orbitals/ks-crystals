import ThermalCrystals.Ground.OneHoleJetLiftHalf
import ThermalCrystals.Ground.OneHoleJetIncrementBound
import ThermalCrystals.PhysicalSmearChoice

/-! # The regular increment on the half-width spectator mask

The smaller smear and the smaller observation ball are used only in the
interior gradient estimate. Clearance identifies both increments and the
full fields, while positivity enlarges the small patch to the prescribed one.
-/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private observationField from ThermalCrystals.Ground.NormingPatchAmplitude

private theorem field_ball_mono {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {r R : ℝ} (hr : r ≤ R) (y : Fin (spectators M l) → Cell) :
    E.oneHoleFieldFn η c r y ≤ E.oneHoleFieldFn η c R y := by
  let S := Λ.supercell l hl
  let F := observationField S E.cell.green η
    (twoHoleRestoredIonic M l hl E.cell.green η c (twoHoleSiteCharge M l hl (greenProjection S c))) y
  have cont : Continuous F :=
    (twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c
      (twoHoleSiteCharge M l hl (greenProjection S c))).continuous.add
      (twoHole_smearField_smooth S E.cell.green_eq η
        (List.ofFn fun i => ((-1 : ℝ), y i))).continuous
  unfold GroundCell.oneHoleFieldFn patchAmplitude
  apply Real.sqrt_le_sqrt
  refine add_le_add le_rfl ?_
  refine add_le_add ?_ le_rfl
  exact setIntegral_mono_set ((cont.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall c R)) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun _ hx => closedBall_subset_closedBall hr hx)

-- Compare the two smooth representatives on precisely the same spectator
-- support, using the same local Green representative for both equalities.
private theorem half_increment_transfer {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (θ : NeutralSmear) (hθ : GreenSmear (ρ / 2) θ.profile)
    (fit : ‖toCoordCLM Λ‖ * (r_obs / 2 + 2 * (ρ / 2)) < δ / 2)
    (clear : r_obs / 2 + 2 * (ρ / 2) ≤ 4 * ρ_c) :
    ∃ L : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
      (p : ColumnIndex (spectators M l)),
      p ∈ oneHoleSupport (cellPoint (Λ.supercell l hl) c) (δ / 2 / (l : ℝ)) (spectators M l) →
      ∀ x : Phys, ‖x‖ < r_obs / 4 →
        E.oneHoleIncrementRep η hη c x p.2.2 = E.oneHoleIncrementRep θ hθ c x p.2.2 ∧
        E.oneHoleFieldFn θ c (r_obs / 2) (fun i => (p.2.2 i).1) ≤
          E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) := by
  have hρ := hη.radius_pos
  obtain ⟨L₁, field⟩ := oneHole_lift_field_same M c hc hδ η hη hr hfit hclear θ hθ
    (half_le_self hρ.le)
  obtain ⟨L₂, orig⟩ := oneHole_lift_clear_increment_of_fit M c hc (δ := δ/2) η hη hr
    (by linarith only [hfit]) hclear
  obtain ⟨L₃, aux⟩ := oneHole_lift_clear_increment_of_fit M c hc (δ := δ/2) θ hθ
    (half_pos hr) (by linarith) clear
  refine ⟨max L₁ (max L₂ L₃), fun l hl hL E p hp x hx => ?_⟩
  obtain ⟨h₁, h₂₃⟩ := max_le_iff.mp hL
  obtain ⟨h₂, h₃⟩ := max_le_iff.mp h₂₃
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  have hx₁ : ‖x‖ < r_obs + ρ := by linarith only [hr, hρ, hx]
  have hx₂ : ‖x‖ < r_obs / 2 + ρ / 2 := by linarith only [hr, hρ, hx]
  exact ⟨(orig l hl h₂ E g x hx₁ p hp).symm.trans (aux l hl h₃ E g x hx₂ p hp),
    (field_ball_mono E c θ hθ (half_le_self hr.le) _).trans_eq (field l hl h₁ E p hp).symm⟩

/-- On the larger mask the exact prescribed smear still gives a linear
increment bound with the same field power, uniformly before the cell. -/
theorem oneHole_lift_increment_half {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (K : ℝ) (L : ℕ), 0 ≤ K ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (q : SectorConfig (spectators M l)),
        oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / 2 / (l : ℝ))
          (spectators M l) q ≠ 0 →
        ∀ x : Phys, ‖x‖ < r_obs / 4 →
          |E.oneHoleIncrementRep η hη c x q| ≤
            K * ‖x‖ * E.oneHoleFieldFn η c r_obs (fun i => (q i).1) := by
  have hρ := hη.radius_pos
  obtain ⟨θ, hθ⟩ := small_green_smear (half_pos hρ)
  have fit : ‖toCoordCLM Λ‖ * (r_obs / 2 + 2 * (ρ / 2)) < δ / 2 := by
    rw [show r_obs / 2 + 2 * (ρ / 2) = (r_obs + 2 * ρ) / 2 by ring, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hfit (by norm_num)
  have clear : r_obs / 2 + 2 * (ρ / 2) ≤ 4 * ρ_c := by linarith only [hr, hρ, hclear]
  obtain ⟨L₀, K, hK, estimate⟩ := oneHoleIncrementRep_le M c (half_pos hδ) hc.separated
    θ hθ (half_pos hr) fit clear
  obtain ⟨L₁, transfer⟩ := half_increment_transfer M c hc hδ η hη hr hfit hclear θ hθ fit clear
  refine ⟨K, max L₀ L₁, hK, fun l hl hL E q hq x hx => ?_⟩
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp hL
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr (show 0 < l from hl)
  have mem := mem_oneHoleSupport_of_smoothRep_ne_zero (div_pos (half_pos hδ) hl') hq
  obtain ⟨eq, paid⟩ := transfer l hl h₁ E ((0 : ℕ), (0 : Fin 2), q) mem x hx
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  have hx' : ‖x‖ < r_obs / 2 / 2 := by linarith only [hx]
  exact (congrArg abs eq).le.trans ((estimate l hl h₀ E g q hq x hx').trans
    (mul_le_mul_of_nonneg_left paid (mul_nonneg hK (norm_nonneg _))))

end ThermalCrystals.Ground
