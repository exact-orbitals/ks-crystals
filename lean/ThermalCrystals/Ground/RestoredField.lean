module

public import ThermalCrystals.Ground.CutoffTrial
public import ThermalCrystals.Ground.ChartSourceField
public import ThermalCrystals.Ground.ColumnLawIntegrals

/-! # The field energy with one electron put back

The field energy near `c` of the spectators, the nuclei and one electron at `c` bounds the field
energy of the spectators alone. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.Transport
open Interacting Spectator SmoothMultiplier LocalEnergy FieldWeightedJets
open RadialCountCutoff Crowding TaggedHessian

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The field energy in the ball of radius `2 * D + a` of the spectators, the nuclei and an
electron put back at `c`. Its spin does not matter. -/
def restoredFieldEnergy (E : GroundCell M l hl) (η : NeutralSmear) (a D : ℝ) (c : Phys)
    (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  let S := Λ.supercell l hl
  CubePartition.fieldEnergy (closedBall 0 (2 * D + a))
    (smearChart S E.cell.green η
      (chargeList M hl (tagJoin (particles_succ M hl) ((reducePosition S c, 0), q))) (toCoord S c))

theorem restoredFieldEnergy_measurable (E : GroundCell M l hl) (η : NeutralSmear)
    (a D : ℝ) (c : Phys) : Measurable (restoredFieldEnergy E η a D c) :=
  (fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c 0 (2 * D + a)).comp
    ((tagJoin (particles_succ M hl)).measurable.comp (measurable_const.prodMk measurable_id))

/-- Where the restored field energy is bounded, the field energy of the spectators alone is bounded.
The field energies of the electron at `c` and of the nuclei are bounded uniformly in the
supercell. -/
theorem spectatorField_le_of_restoredField (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ a K : ℝ} (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (haδ : 2 * a ≤ δ) (hK : 0 < K) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
      (D R : ℝ), 1 ≤ D → 0 ≤ R → R ≤ 2 * D + a → R ≤ 4 * D →
      ChartFits (Λ.supercell l hl) (2 * D) →
      ∀ q : Fin (spectators M l) → Cell × Fin 2,
        restoredFieldEnergy E η a D c q ≤ 2 * (K * D ^ 3) →
        localFieldEnergy (Λ.supercell l hl) E.cell.green η c (closedBall 0 R) q ≤ F * D ^ 3 := by
  obtain ⟨B, hB, hnuc⟩ := ground_nuclear_field_bound M η
  obtain ⟨b, hb, hshort⟩ := short_kernel_uniform_data Λ η hη hδ hsep haδ
  let V := volume.real (ball (0 : Phys) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  let F := 6 * K + 12 * Real.pi * b + 192 * B ^ 2 * V
  refine ⟨F, by dsimp [F]; positivity, ?_⟩
  intro l hl E c D R hD hR hRa hRD hfit q hq
  let S := Λ.supercell l hl
  let G := E.cell.green
  let z₀ := reducePosition S c
  have hG : IsPeriodicGreen S G := E.cell.green_eq
  have hD3 : 1 ≤ D ^ 3 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hD 3
  have hself := single_source_fieldEnergy_le_of_chartFits (R := R)
    (chartFits_mono hfit (by linarith) : ChartFits S (8 * (D / 4)))
    (by linarith) hG η (-1) z₀ (toCoord S c) 0
  have hself' : CubePartition.fieldEnergy (closedBall 0 R)
      (smearChart S G η [((-1 : ℝ), z₀)] (toCoord S c)) ≤ 4 * Real.pi * b := by
    refine hself.trans ?_
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    exact mul_le_mul_of_nonneg_left (hshort l hl G hG).1 (by positivity)
  have hcomp := localFieldEnergy_le_restoredField_tagJoin M η E (hnuc l hl G hG) c
    (isCompact_closedBall 0 R) z₀ 0 q
  have hres := (smearChart_fieldEnergy_mono S hG η
    (chargeList M hl (tagJoin (particles_succ M hl) ((z₀, 0), q))) (toCoord S c) 0 hRa).trans hq
  have hcube : R ^ 3 ≤ 64 * D ^ 3 := by
    have := pow_le_pow_left₀ hR hRD 3
    linarith [show (4 * D) ^ 3 = 64 * D ^ 3 by ring]
  rw [volume_closedBall_eq hR] at hcomp
  refine hcomp.trans ?_
  change 3 * _ + 3 * _ + 3 * B ^ 2 * (R ^ 3 * V) ≤ F * D ^ 3
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hres (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left hself' (by norm_num : (0:ℝ) ≤ 3))) le_rfl).trans ?_
  dsimp only [F]
  linarith [mul_le_mul_of_nonneg_left hD3 (by positivity : 0 ≤ 12 * Real.pi * b),
    mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 3 * B ^ 2 * V)]

end ThermalCrystals.Ground.Transport
