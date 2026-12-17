import ThermalCrystals.Ground.CrossRadiusSupermean

/-!
# The cross-radius off-diagonal double integral

`slotMean_offDiagonal` (B5) with two radii: the chart ball of receivers has radius `r ≤ s` and the
ball of tags has radius `s`. The inner integral is bounded by `crossBall_core`, which gains the
factor `r²s` instead of the `s³` that B4 gives.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator

open private slotMean_smear slotMean_mass slotMean_mass_pos slotMean_ae slotMean_propN
  slotMean_integrableOn_shiftedStress slotMean_ball_eq slotMean_off_aesm slotMean_offAt
  from ThermalCrystals.Ground.SlotSupermean

variable {Λ : Lattice}

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **B5 with two radii.** -/
theorem GroundCell.crossRadius_offDiagonal (E : GroundCell M l hl) {D a K r s : ℝ} {c : Phys}
    (hB1 : ∀ᵐ y : Phys, ∀ (c : Phys) (a K : ℝ),
      E.shiftedForm c a K y (E.column (greenProjection (Λ.supercell l hl) y)) =
        E.shiftedStress c a K y)
    (hNE : ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2)
    (hsep : ChartSeparated M c a) (hr : 0 < r) (hrs : r ≤ s) (hsa : 16 * s ≤ a / 24)
    (hK : D / a ^ 2 ≤ K) :
    IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) s) ∧
      IntegrableOn (fun z => ∫ x in ball (0 : Phys) r,
          E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) s) ∧
      ∫ z in ball (0 : Phys) s, ∫ x in ball (0 : Phys) r,
          E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
        128 * slotMean_mass * r ^ 2 * s * ∫ z in ball (0 : Phys) s, E.shiftedStress c a K (c + z) := by
  have hs : 0 < s := hr.trans_le hrs
  have hI := slotMean_integrableOn_shiftedStress E c a K hs
  have hq : QuasiMeasurePreserving (fun z : Phys => c + z) volume volume :=
    (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving
  have hNx := hq.ae hNE
  have hnonneg : ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      (∀ θ, SpectatorFormDomain E θ v) →
        0 ≤ ∫ x in ball (0 : Phys) r, E.shiftedForm c a K (c + x) v := by
    intro v hv
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae hNx, ae_restrict_mem measurableSet_ball] with x hx hxB
    have hd : ‖c + x - c‖ < a / 24 := by
      rw [add_sub_cancel_left]
      linarith [mem_ball_zero_iff.1 hxB]
    have h1 := hx c hsep hd v (hv _)
    have h2 : D / a ^ 2 * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
        K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v :=
      mul_le_mul_of_nonneg_right hK (countForm_nonneg _ _)
    show 0 ≤ E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
      centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2 +
        K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v
    linarith
  have hdom := hq.ae (ae_greenProjection_of_ae_cellMeasure _ E.column_mem_formDomain_receiver)
  obtain ⟨D₀, hD₀, hNF⟩ := slotMean_propN
  have hup : ∀ᵐ z : Phys, z ∈ ball (0 : Phys) s →
      ∫ x in ball (0 : Phys) r, E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
        128 * slotMean_mass * r ^ 2 * s * E.shiftedStress c a K (c + z) := by
    filter_upwards [hq.ae (slotMean_ae E hNE), hq.ae hB1, hdom] with z h4 h1 hd hz
    have hz' : ‖c + z - c‖ < s := by
      rw [add_sub_cancel_left]
      exact mem_ball_zero_iff.1 hz
    have e1 : E.shiftedForm c a K (c + z)
        (E.column (greenProjection (Λ.supercell l hl) (c + z))) = E.shiftedStress c a K (c + z) :=
      h1 c a K
    have hB4 := h4 c hsep (4 * s) (by linarith) (by linarith) (by linarith) K hK _ (hd _)
    have hnn : ∀ᵐ t : Phys, ‖t - c‖ < a / 24 →
        0 ≤ E.shiftedForm c a K t (E.column (greenProjection (Λ.supercell l hl) (c + z))) := by
      filter_upwards [hNE] with t ht hdt
      have h1 := ht c hsep hdt _ (hd _)
      have h2 : D / a ^ 2 * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a))
          (E.column (greenProjection (Λ.supercell l hl) (c + z))) ≤
          K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a))
            (E.column (greenProjection (Λ.supercell l hl) (c + z))) :=
        mul_le_mul_of_nonneg_right hK (countForm_nonneg _ _)
      show 0 ≤ E.spectatorForm (greenProjection (Λ.supercell l hl) t) _ +
        centreCharge M c / ‖t - c‖ * ‖E.column (greenProjection (Λ.supercell l hl) (c + z))‖ ^ 2 +
          K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) _
      linarith
    have hgood : ∀ᵐ y₀ : Phys, (∀ p, crystalNucleus M p ≠ y₀) ∧
        ∀ (j : Fin 3 → Fin l) (s : M.Site),
          E.greenRep (greenProjection (Λ.supercell l hl) y₀ - nucleusCell M l hl j s) =
            E.cell.green (greenProjection (Λ.supercell l hl) y₀ - nucleusCell M l hl j s) :=
      (nuclearForm_ae_not_nucleus M).and E.nuclearForm_ae_greenRep_nucleus
    have key := (E.crossBall_core hsep hr hrs hsa (hd _) hnn hgood hB4).2
    rw [e1] at key
    exact key
  have heq : ∀ᵐ z : Phys, volume.real (ball (0 : Phys) r) *
        (E.rellichStress (greenProjection (Λ.supercell l hl) (c + z)) +
          K * E.chartCount c a (c + z)) +
      slotMean_offAt E c r (greenProjection (Λ.supercell l hl) (c + z))
        (E.column (greenProjection (Λ.supercell l hl) (c + z))) +
      (∫ x in ball (0 : Phys) r, centreCharge M c / ‖c + x - c‖) *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + z)) =
      ∫ x in ball (0 : Phys) r, E.shiftedForm c a K (c + x) (E.chartColumn c z) := by
    filter_upwards [hdom, hq.ae (ae_greenProjection_of_ae_cellMeasure _ E.spectatorForm_column)]
      with z hd hs
    have hsz : E.spectatorForm (greenProjection (Λ.supercell l hl) (c + z))
        (E.column (greenProjection (Λ.supercell l hl) (c + z))) =
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + z)) := hs
    rw [← hsz]
    exact (slotMean_ball_eq E c a K r (hd _)).symm
  have hπ : QuasiMeasurePreserving
      (fun z : Phys => greenProjection (Λ.supercell l hl) (c + z)) volume μcell :=
    (quasiMeasurePreserving_greenProjection _).comp hq
  have m1 : AEStronglyMeasurable
      (fun z : Phys => E.rellichStress (greenProjection (Λ.supercell l hl) (c + z))) volume := by
    simpa only [Function.comp_def] using
      E.integrable_rellichStress_μcell.aestronglyMeasurable.comp_quasiMeasurePreserving hπ
  have m2 : AEStronglyMeasurable (fun z : Phys => E.chartCount c a (c + z)) volume := by
    simpa only [Function.comp_def] using
      (E.aemeasurable_chartCount c a).aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have m4 : AEStronglyMeasurable
      (fun z : Phys => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + z))) volume :=
    (E.measurable_rellichDensity.comp
      ((measurable_greenProjection _).comp (measurable_const_add c))).aestronglyMeasurable
  have mg : AEStronglyMeasurable (fun z => ∫ x in ball (0 : Phys) r,
      E.shiftedForm c a K (c + x) (E.chartColumn c z)) volume :=
    ((((m1.add (m2.const_mul K)).const_mul _).add (slotMean_off_aesm E c r)).add
      (m4.const_mul _)).congr heq
  have hg : IntegrableOn (fun z => ∫ x in ball (0 : Phys) r,
      E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) s) := by
    refine Integrable.mono' (hI.const_mul (128 * slotMean_mass * r ^ 2 * s)) mg.restrict ?_
    filter_upwards [ae_restrict_of_ae hup, ae_restrict_of_ae hdom,
      ae_restrict_mem measurableSet_ball] with z hu hd hz
    exact (Real.norm_of_nonneg (hnonneg _ hd)).trans_le (hu hz)
  refine ⟨hI, hg, ?_⟩
  calc ∫ z in ball (0 : Phys) s, ∫ x in ball (0 : Phys) r,
        E.shiftedForm c a K (c + x) (E.chartColumn c z)
      ≤ ∫ z in ball (0 : Phys) s, 128 * slotMean_mass * r ^ 2 * s *
          E.shiftedStress c a K (c + z) := by
        refine setIntegral_mono_ae_restrict hg (hI.const_mul _) ?_
        filter_upwards [ae_restrict_of_ae hup, ae_restrict_mem measurableSet_ball] with z hu hz
        exact hu hz
    _ = 128 * slotMean_mass * r ^ 2 * s * ∫ z in ball (0 : Phys) s, E.shiftedStress c a K (c + z) :=
        integral_const_mul _ _

end Cell

end ThermalCrystals.Ground
