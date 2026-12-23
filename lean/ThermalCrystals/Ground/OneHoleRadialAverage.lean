module

public import ThermalCrystals.Ground.NuclearFormBound
public import ThermalCrystals.CountNuclearLoss

/-! A radial average of the spectator form over tag positions is bounded by the original form plus
the nuclear correction from the one-sided Green decomposition. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The radial point-minus-smear correction at the nuclei, before replacing
the short kernels by inverse-distance poles. -/
def radialAverageNuclearCorrection (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (η : Phys → ℝ) (y : Phys) : ℝ :=
  let _ := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
    M.charge s * greenPeriodize (Λ.supercell l hl) (smearKernel η)
      (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s)

private theorem GroundCell.radialAverage_tagAverage_le (E : GroundCell M l hl)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) :
    ∀ᵐ y : Phys, ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      ∫ t, η t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2 ≤
        tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 +
          radialAverageNuclearCorrection M l hl η y := by
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  filter_upwards [ae_not_nucleus M, E.ae_greenRep_nucleus]
    with y hnuc hrep
  let z := greenProjection S y
  filter_upwards [E.ae_spectatorPoint_ne z] with p hp
  simp_rw [greenProjection_add]
  rw [(integral_smear_tagPotential M hl E.cell.green_eq.1 hη z p.2.2).2]
  have hn (j : Fin 3 → Fin l) (s : M.Site) : z - nucleusCell M l hl j s ≠ 0 :=
    greenProjection_sub_nucleusCell_ne_zero M l hl hnuc j s
  rw [tagPotential_congr M hl
    (H := fun θ => (E.greenRep θ - greenPeriodize S (smearKernel η) θ) +
      pointShortMass η / S.vol)
    (fun k => E.green_smear hη (sub_ne_zero.mpr (hp k).1))
    (fun j s => E.green_smear hη (hn j s))]
  rw [tagPotential_add M hl, tagPotential_sub M hl, tagPotential_const,
    tagPotential_congr M hl (fun k => (hp k).2) hrep]
  have hrepulsive : 0 ≤ ∑ k, greenPeriodize S (smearKernel η) ((p.2.2 k).1 - z) :=
    Finset.sum_nonneg fun k _ =>
      greenPeriodize_smearKernel_nonneg S hη (sub_ne_zero.mpr (hp k).1)
  have hmass : 0 ≤ pointShortMass η / S.vol :=
    div_nonneg (pointShortMass_nonneg hη) (abs_nonneg _)
  unfold tagPotential radialAverageNuclearCorrection at *
  linarith only [hrepulsive, hmass]

/-- For a radial weight of fixed finite radius, the average over tag positions of the fixed
spectator form is at most the original form plus the periodized nuclear short-kernel correction. The
a.e. tag set does not depend on the vector; no single-centre separation condition is needed. -/
theorem GroundCell.radialAverage_spectatorForm_le (E : GroundCell M l hl)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) :
    ∀ᵐ y : Phys, ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
      ∫ t, η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          radialAverageNuclearCorrection M l hl η y * ‖v‖ ^ 2 := by
  filter_upwards [E.radialAverage_tagAverage_le hη] with y hy v hv
  exact E.integral_spectatorForm_le hη hv hy

/-- The nuclear correction is bounded by the periodized truncated Coulomb field, including all
lattice translates in the smear range. -/
theorem radialAverageNuclearCorrection_le {b R : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) (hbR : b ≤ R) (y : Phys) :
    radialAverageNuclearCorrection M l hl η y ≤
      nuclearTruncField M l hl R (greenProjection (Λ.supercell l hl) y) := by
  unfold radialAverageNuclearCorrection nuclearTruncField
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => ?_
  apply mul_le_mul_of_nonneg_left _ (M.charge_pos s).le
  rw [← pointShort_eq_smearKernel]
  exact greenPeriodize_pointShort_le_truncCoulomb _ hη hbR _

end ThermalCrystals.Ground
