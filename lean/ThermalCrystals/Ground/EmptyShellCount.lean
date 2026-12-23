module

public import ThermalCrystals.Ground.EmptyShellFormBound
public import ThermalCrystals.Ground.SpectatorForm
public import ThermalCrystals.Ground.GaussianGreen
public import ThermalCrystals.TaggedHessianPositionExchange

/-!
# The bound with a fixed ball for the count

For a held electron at `y`, `5a/24 ≤ |y - c| ≤ 19a/24`, the ball of radius `a/8` about `y`
contains no nucleus, and the ball of radius `a/4` about `y` lies in the ball of radius `2a` about
`c`. So the lower bound at `y`, which counts the other electrons near `y`, gives a lower bound
that counts those in the fixed ball about `c`. It holds for vectors in the domain of the operator,
and in particular for the ground state.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open Interacting Spectator

/-- The ball of radius `a/4` about `y` lies in the ball of radius `2a` about `c`. -/
theorem count_ball_subset (S : Lattice) {a : ℝ} (ha : 0 < a)
    {c y : Phys} (hy : ‖y - c‖ ≤ 19*a/24) :
    torusBall S y (2*(a/8)) ⊆ torusBall S c (2*a) := by
  apply Set.image_mono
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  have hc : dist y c ≤ 19*a/24 := by simpa only [dist_eq_norm] using hy
  linarith [dist_triangle x y c]

/-- If the ball of radius `a` about `c` contains no nucleus other than possibly `c`, then the ball
of radius `a/8` about `y` contains no nucleus. -/
theorem awayFromNuclei_of_separation {Λ : Lattice} (M : NeutralMotif Λ)
    (l : ℕ) (hl : 1 ≤ l) {a : ℝ} (ha : 0 < a) {c y : Phys}
    (hin : 5*a/24 ≤ ‖y - c‖) (hout : ‖y - c‖ ≤ 19*a/24)
    (sep : ∀ s n, crystalNucleus M ⟨s, n⟩ = c ∨ a ≤ ‖c - crystalNucleus M ⟨s, n⟩‖) :
    AwayFromNuclei M l hl (a/8) (greenProjection (Λ.supercell l hl) y) := by
  apply awayFromNuclei_of_crystalNucleus
  intro s n
  rcases sep s n with he | hh
  · rw [he]
    linarith
  · have h := dist_triangle c y (crystalNucleus M ⟨s, n⟩)
    rw [dist_comm c y] at h
    simp only [dist_eq_norm] at h
    linarith

/-- A larger set contains more electrons. -/
theorem countForm_mono {S : Lattice} {n : ℕ} {U V : Set Cell} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (h : U ⊆ V) (v : ColumnSpace S n) :
    countForm U v ≤ countForm V v := by
  apply integral_mono (integrable_countForm hU v) (integrable_countForm hV v)
  intro p
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ _ (add_le_add_right (electronCount_mono h p.2.2) 1)
  exact add_nonneg zero_le_one (electronCount_le U p.2.2).1

/-- The bound for the held electron at almost every point `z` of the supercell. The set of points
is the same for all radii, all centres and all vectors in the domain of the operator. -/
theorem GroundCell.ae_cell_held_away_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl), let S := Λ.supercell l hl
      ∀ᵐ z ∂cellMeasure S, ∀ {a : ℝ}, 0 < a → 2*(a/8) < greenInjectivityRadius S →
        ∀ (c y : Phys), greenProjection S y = z → ‖y - c‖ ≤ 19*a/24 →
          AwayFromNuclei M l hl (a/8) z →
          (∀ v : ColumnSpace S (spectators M l), SpectatorOperatorDomain E z v →
            -(D/a^2) * countForm (torusBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
          -(D/a^2) * countForm (torusBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨K, hK, low⟩ := GroundCell.ae_radialShell_form_lower
  refine ⟨128*K, by positivity, ?_⟩
  intro Λ M l hl E S
  filter_upwards [low E, E.column_mem_operatorDomain, E.spectatorForm_column] with z hz hzop hzform
  intro a ha fit c y hproj hdist clear
  have hscale : 128*K/a^2 = 2*(K/(a/8)^2) := by ring
  have op (v : ColumnSpace S (spectators M l)) (hv : SpectatorOperatorDomain E z v) :
      -(128*K/a^2) * countForm (torusBall S c (2*a)) v ≤ E.spectatorForm z v := by
    have hlocal := E.spectatorForm_lower_of_sector hv (measurableSet_radialCoreBall S y (2*(a/8)))
      (hz y hproj (by positivity : 0 < a/8) fit clear)
    rw [hscale]
    apply le_trans _ hlocal
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
    exact countForm_mono (measurableSet_radialCoreBall ..) (measurableSet_radialCoreBall ..)
      (count_ball_subset S ha hdist) v
  exact ⟨op, (op (E.column z) hzop).trans_eq hzform⟩

/-- What holds for almost every point of the cell holds for the projection of almost every point
of `ℝ³`. -/
theorem ae_greenProjection_of_ae_cellMeasure (S : Lattice) {P : Cell → Prop}
    (hP : ∀ᵐ z ∂cellMeasure S, P z) : ∀ᵐ y : Phys, P (greenProjection S y) := by
  have h : P =ᵐ[μcell] (fun _ => True) :=
    ((ae_cellMeasure_iff S).mp hP).mono fun _ hx => eq_true hx
  filter_upwards [ae_lift_congr S h] with y hy
  exact of_eq_true hy

/-- The bound for the held electron at almost every point `y` of `ℝ³` with
`5a/24 ≤ |y - c| ≤ 19a/24`. The set of points is the same for all radii, all centres and all
vectors. -/
theorem GroundCell.ae_held_away_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl), let S := Λ.supercell l hl
      ∀ᵐ y : Phys, ∀ {a : ℝ}, 0 < a → 2*(a/8) < greenInjectivityRadius S →
        ∀ c : Phys, 5*a/24 ≤ ‖y - c‖ → ‖y - c‖ ≤ 19*a/24 →
          (∀ s n, crystalNucleus M ⟨s, n⟩ = c ∨ a ≤ ‖c - crystalNucleus M ⟨s, n⟩‖) →
          let z := greenProjection S y
          (∀ v : ColumnSpace S (spectators M l), SpectatorOperatorDomain E z v →
            -(D/a^2) * countForm (torusBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
          -(D/a^2) * countForm (torusBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨D, hD, lower⟩ := GroundCell.ae_cell_held_away_lower
  refine ⟨D, hD, ?_⟩
  intro Λ M l hl E S
  filter_upwards [ae_greenProjection_of_ae_cellMeasure S (lower E)] with y hy
  intro a ha fit c hin hout sep
  exact hy ha fit c y rfl hout (awayFromNuclei_of_separation M l hl ha hin hout sep)

end ThermalCrystals.Ground
