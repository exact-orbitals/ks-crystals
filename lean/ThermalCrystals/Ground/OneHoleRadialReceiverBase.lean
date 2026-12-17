import ThermalCrystals.Ground.NuclearFormBound
import ThermalCrystals.SharedCountHardyPoleCover

/-! # The radial base for signed field receiver packets

The one-sided Green split is used before any choice of a separated chart.
All attractive short kernels stay in a single nuclear correction, while
the repulsive short kernels and the neutral Ewald correction can be dropped. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The radial point-minus-smear correction at the nuclei, before replacing
the short kernels by inverse-distance poles. -/
def radialReceiverNuclearCorrection (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (η : Phys → ℝ) (y : Phys) : ℝ :=
  let _ := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
    M.charge s * greenPeriodize (Λ.supercell l hl) (smearKernel η)
      (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s)

private theorem GroundCell.radialReceiver_tagAverage_le (E : GroundCell M l hl)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) :
    ∀ᵐ y : Phys, ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      ∫ t, η t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2 ≤
        tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 +
          radialReceiverNuclearCorrection M l hl η y := by
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  filter_upwards [nuclearForm_ae_not_nucleus M, E.nuclearForm_ae_greenRep_nucleus]
    with y hnuc hrep
  let z := greenProjection S y
  filter_upwards [E.nuclearForm_ae_spectator z] with p hp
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
      nuclearForm_greenPeriodize_smearKernel_nonneg S hη (sub_ne_zero.mpr (hp k).1)
  have hmass : 0 ≤ pointShortMass η / S.vol :=
    div_nonneg (pointShortMass_nonneg newtonEnclosedMassLaw hη) (abs_nonneg _)
  unfold tagPotential radialReceiverNuclearCorrection at *
  linarith only [hrepulsive, hmass]

/-- For an arbitrary radial base of fixed finite radius, the receiver
average of the fixed spectator form is at most the original form plus the
periodized nuclear short-kernel correction. The a.e. tag set does not
depend on the vector; no single-centre separation condition is needed. -/
theorem GroundCell.radialReceiver_spectatorForm_le (E : GroundCell M l hl)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) :
    ∀ᵐ y : Phys, ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
      ∫ t, η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          radialReceiverNuclearCorrection M l hl η y * ‖v‖ ^ 2 := by
  obtain ⟨hm, hB, hR⟩ := nuclearForm_smear_weight hη
  filter_upwards [E.radialReceiver_tagAverage_le hη] with y hy v hv
  rw [E.integral_receiverAverage_spectatorForm hv y hm hB hR, hη.mass_one, one_mul, one_mul]
  unfold GroundCell.spectatorForm
  rw [E.columnCoulombForm_eq_tagPotential_add hv]
  have hI := integrable_receiverAverage_tagPotential_column E y hm hB hR v
  have hT := E.integrable_tagPotential_column hv
  have hV : Integrable (fun p => ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hnorm : ‖v‖ ^ 2 =
      ∫ p, ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    have h' := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h'
  have hle : ∫ p, (∫ t, η t * tagPotential M l hl E.cell.green
        (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤
      (∫ p, tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) +
        radialReceiverNuclearCorrection M l hl η y * ‖v‖ ^ 2 := by
    rw [hnorm, ← integral_const_mul, ← integral_add hT (hV.const_mul _)]
    refine integral_mono_ae hI (hT.add (hV.const_mul _)) ?_
    filter_upwards [hy] with p hp
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖v p‖)
    linarith
  linarith


/-- The exact nuclear correction is bounded by the existing periodized
truncated Coulomb field, including all lifts in range of the base smear. -/
theorem radialReceiverNuclearCorrection_le {b R : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) (hbR : b ≤ R) (y : Phys) :
    radialReceiverNuclearCorrection M l hl η y ≤
      nuclearTruncField M l hl R (greenProjection (Λ.supercell l hl) y) := by
  unfold radialReceiverNuclearCorrection nuclearTruncField
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => ?_
  apply mul_le_mul_of_nonneg_left _ (M.charge_pos s).le
  rw [← pointShort_eq_smearKernel]
  exact greenPeriodize_pointShort_le_truncCoulomb _ hη hbR _

end ThermalCrystals.Ground
