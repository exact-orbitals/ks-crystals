import ThermalCrystals.SharedCountCalibratedKinetic
import ThermalCrystals.SharedCountCalibratedCoulomb

/-! # Calibrated physical trial costs for one input eigenket

The replacement kets, their antisymmetrization and the multiplicity
are those of the warm construction. The conclusions hold for a specified
input level, before summation with any ground probabilities. -/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate BlobBudget TraceForm
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}

private theorem entry_finite {c : ℕ → ℝ} (hc : ∀ i, 0 < c i)
    {f : ℕ → ℝ≥0∞} (h : ∑' i, ENNReal.ofReal (c i) * f i ≠ ⊤) (i : ℕ) : f i ≠ ⊤ := by
  intro ht
  have b := le_tsum (fun i => ENNReal.ofReal (c i) * f i) i
  rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc i)).ne'] at b
  exact h (top_le_iff.mp b)

private theorem max_zero_mul (a c : ℝ) (hc : 0 ≤ c) : max a 0 * c = max (a*c) 0 := by
  rw [max_mul_of_nonneg _ _ hc, zero_mul]

/-- The signed physical trial estimate at each original level. The auxiliary
strictly positive trace certifies individual integrability, while the estimate
uses no thermal probability or degeneracy factor. -/
theorem prepared_level_coulomb_le (w : CalibratedWindow d M β) (k : ℕ) :
    (w.levelKetCoulombPart 1 k).toReal - (w.levelKetCoulombPart (-1) k).toReal ≤
      w.D.coulForm (w.D.level k) +
        (∫ x, blobCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq) (w.D.inside x)
          (w.trial.profile x) x * ‖w.D.level k x‖ ^ 2 ∂fermionConfigMeasure w.D.S w.D.N) +
        calibratedCoulombConst d w.D.A w.D.r * w.D.K^(3/2:ℝ) * ‖w.D.level k‖^2 := by
  have hfin : CalibratedKetCoulombFinite d M β := calibratedKetCoulombFinite
  have iC : Integrable w.trial.coulomb w.D.ν := (hfin w).1
  obtain ⟨fp, fn⟩ := (hfin w).2 ((calibrated_ket_kinetic d M β w).1)
  let S := w.D.S
  let μ_N := fermionConfigMeasure S w.D.N
  let c := canonicalGibbs w.D.B.levels
  let Ge := evenGreen w.D.B.green_eq
  let Ve := coulomb M w.D.l w.D.hl Ge
  let Δe := fun x => blobCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x
  let CE_const := calibratedCoulombConst d w.D.A w.D.r * w.D.K ^ (3 / 2 : ℝ)
  have hpos_eq :
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N) =
        ∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart 1 k := by
    simpa only [one_mul] using w.ketTrace_coulomb_parts_eq_levels 1 (Or.inl rfl)
  have hneg_eq :
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N) =
        ∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart (-1) k := by
    simpa only [neg_one_mul] using w.ketTrace_coulomb_parts_eq_levels (-1) (Or.inr rfl)
  have fp' : (∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart 1 k) ≠ ⊤ := hpos_eq ▸ fp
  have fn' : (∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart (-1) k) ≠ ⊤ := hneg_eq ▸ fn
  have hSk_pos := entry_finite (canonicalGibbs_pos w.D.B.levels) fp'
  have hSk_neg := entry_finite (canonicalGibbs_pos w.D.B.levels) fn'
  obtain ⟨hΔ_int, _⟩ := w.trial_coulomb_level_hasSum iC
  have hVe_ae :
      (fun x => coulomb M w.D.l w.D.hl w.D.B.green x * ‖w.D.level k x‖ ^ 2) =ᵐ[μ_N]
        fun x => Ve x * ‖w.D.level k x‖ ^ 2 :=
    (coulomb_congr_ae M w.D.l w.D.hl (evenGreen_ae w.D.B.green_eq).symm).mono fun x hx =>
      congrArg (· * ‖w.D.level k x‖ ^ 2) hx
  have hVe_int : Integrable (fun x => Ve x * ‖w.D.level k x‖ ^ 2) μ_N :=
    ((w.D.B.level_gated_form w.D.gate w.J w.D.gate_le k).1).congr hVe_ae
  have hVe_val : (∫ x, Ve x * ‖w.D.level k x‖ ^ 2 ∂μ_N) = w.D.coulForm (w.D.level k) :=
    integral_congr_ae hVe_ae.symm
  have hCE_int : Integrable (fun x => CE_const * ‖w.D.level k x‖ ^ 2) μ_N :=
    (L2_integrable_norm_sq (w.D.level k)).const_mul CE_const
  have hCE_val : (∫ x, CE_const * ‖w.D.level k x‖ ^ 2 ∂μ_N) =
      CE_const * ‖w.D.level k‖ ^ 2 := by
    rw [integral_const_mul, L2_integral_norm_sq]
  have hF_int : Integrable (fun x => w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2) μ_N := by
    refine ((hVe_int.add (hΔ_int k)).add hCE_int).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply, CalibratedWindow.levelComparisonWeight, Ve, Δe, CE_const, Ge]
    ring
  have hF_val : (∫ x, w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2 ∂μ_N) =
      w.D.coulForm (w.D.level k) +
        (∫ x, Δe x * ‖w.D.level k x‖ ^ 2 ∂μ_N) +
        CE_const * ‖w.D.level k‖ ^ 2 := by
    have h12_int : Integrable
        (fun x => Ve x * ‖w.D.level k x‖ ^ 2 + Δe x * ‖w.D.level k x‖ ^ 2) μ_N :=
      hVe_int.add (hΔ_int k)
    have heq : (fun x => w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2) =
        fun x => (Ve x * ‖w.D.level k x‖ ^ 2 + Δe x * ‖w.D.level k x‖ ^ 2) +
          CE_const * ‖w.D.level k x‖ ^ 2 := by
      funext x
      dsimp only [CalibratedWindow.levelComparisonWeight, Ve, Δe, CE_const, Ge]
      ring
    rw [heq, integral_add h12_int hCE_int,
      integral_add hVe_int (hΔ_int k), hVe_val, hCE_val]
  have hFp_int :
      Integrable (fun x => max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) μ_N := by
    refine (hF_int.sup (integrable_zero _ _ _)).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.sup_apply, Pi.zero_apply]
    exact (max_zero_mul _ _ (sq_nonneg _)).symm
  have hFm_int :
      Integrable (fun x => max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) μ_N := by
    refine (hF_int.neg.sup (integrable_zero _ _ _)).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]
    rw [← neg_mul, ← max_zero_mul _ _ (sq_nonneg _)]
  have hFp_lin :
      (∫⁻ x, ENNReal.ofReal (max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N) =
        ENNReal.ofReal (∫ x, max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) :=
    (ofReal_integral_eq_lintegral_ofReal hFp_int
      (ae_of_all _ fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))).symm
  have hFm_lin :
      (∫⁻ x, ENNReal.ofReal (max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N) =
        ENNReal.ofReal (∫ x, max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) :=
    (ofReal_integral_eq_lintegral_ofReal hFm_int
      (ae_of_all _ fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))).symm
  have hineq := w.levelKetCoulombPart_add_le k
  change w.levelKetCoulombPart 1 k +
      (∫⁻ x, ENNReal.ofReal (max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N) ≤
    w.levelKetCoulombPart (-1) k +
      (∫⁻ x, ENNReal.ofReal (max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N)
    at hineq
  rw [hFm_lin, hFp_lin] at hineq
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hSk_neg k, ENNReal.ofReal_ne_top⟩) hineq
  rw [ENNReal.toReal_add (hSk_pos k) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (hSk_neg k) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal
      (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)),
    ENNReal.toReal_ofReal
      (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))] at htoReal
  have hdiff :
      (∫ x, max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) -
        (∫ x, max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) =
      ∫ x, w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2 ∂μ_N := by
    rw [← integral_sub hFp_int hFm_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  linarith [htoReal, hdiff, hF_val]


variable (w : CalibratedWindow d M β)

theorem occupiedBound_nonneg (a : Fin 3) : 0 ≤ w.occupiedBound a := by
  unfold PhysicalBoundary.CalibratedWindow.occupiedBound
  have hint : 0 ≤ ∫ v, (fderiv ℝ d.u v (EuclideanSpace.single a 1)) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  positivity


/-- The kinetic price for every prepared ket in a fixed input level, including
all chart outcomes. The old interior kinetic energy is subtracted at that level. -/
theorem prepared_level_kinetic_le (n : ℕ) :
    let S := w.D.S
    let μ := fermionConfigMeasure S w.D.N
    let U := radialCoreBall S w.D.z w.D.t
    let inside := (1 / 2 : ℝ) * ∑ k : Fin w.D.N, ∑ a : Fin 3,
      ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k).1 * ‖sectorGradient S (w.D.level n) k a x‖^2 ∂μ
    (∑' I : CrowdedPlacement (M.q * w.D.l ^ 3) 2,
      ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        ∑' j, ∫⁻ z, TraceForm.sectorKinENN S
          ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
          ∂fermionConfigMeasure S (innerCount I.val - 2 + 2)) ≤
      ENNReal.ofReal (w.D.kinForm (w.D.level n) - inside +
        ((1/2 : ℝ) * ∑ a : Fin 3, w.occupiedBound a) * ‖w.D.level n‖^2) := by
  classical
  intro S μ U inside
  let E_fam := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ
  let Inside := CrowdedPlacement (M.q * w.D.l ^ 3) 2
  have : Fintype Inside := Fintype.ofFinite _
  have hU : MeasurableSet U := measurableSet_radialCoreBall S w.D.z w.D.t
  have hE : ∀ k, MeasurableSet (E_fam k) :=
    measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ
  have hmI (I : Inside) : MeasurableSet (placementEvent U E_fam I) :=
    measurableSet_acceptedChamber _ hU (hE _)
  let B_occ : ℝ := (1 / 2 : ℝ) * ∑ a : Fin 3, w.occupiedBound a
  have hB_nn : 0 ≤ B_occ :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => occupiedBound_nonneg w a)
  let rI (I : Inside) : ℝ :=
    (1 / 2) *
      ((∑ a : Fin 3, w.occupiedBound a) *
        (∫ x in placementEvent U E_fam I, ‖w.D.level n x‖ ^ 2 ∂μ) +
       ∑ a : Fin 3, ∑ i : Fin (outerCount I.val),
        (∫ x in placementEvent U E_fam I,
          ‖hardySectorGradient S (w.D.level n) (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ))
  have hrI_nn (I : Inside) : 0 ≤ rI I :=
    mul_nonneg (by norm_num)
      (add_nonneg
        (mul_nonneg (Finset.sum_nonneg fun a _ => occupiedBound_nonneg w a)
          (integral_nonneg fun _ => sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          integral_nonneg fun _ => sq_nonneg _))
  have hsum_I :
      (∑ I : Inside,
        ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
          ∑' j, ∫⁻ z, TraceForm.sectorKinENN S
            ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
            ∂fermionConfigMeasure S (innerCount I.val - 2 + 2)) ≤
      ENNReal.ofReal (∑ I : Inside, rI I) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun I _ => hrI_nn I]
    exact Finset.sum_le_sum fun I _ => w.chart_level_ketKin_le I n
  have hext_axis (a : Fin 3) :
      (∑ I : Inside, ∑ i : Fin (outerCount I.val),
        ∫ x in placementEvent U E_fam I,
          ‖hardySectorGradient S (w.D.level n) (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ) ≤
      ∑ k : Fin w.D.N,
        ∫ x, (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
          ‖hardySectorGradient S (w.D.level n) k a x‖ ^ 2 ∂μ := by
    have hint_lhs (I : Inside) :
        Integrable
          ((placementEvent U E_fam I).indicator fun x =>
            ∑ i : Fin (outerCount I.val),
              ‖hardySectorGradient S (w.D.level n)
                (placementChart I (Sum.inr i)) a x‖ ^ 2) μ := by
      refine (integrable_finsetSum _ fun i _ =>
        L2_integrable_norm_sq
          (hardySectorGradient S (w.D.level n) (placementChart I (Sum.inr i)) a)).indicator
        (hmI I)
    have hint_rhs (k : Fin w.D.N) :
        Integrable
          (fun x : SectorConfig w.D.N =>
            (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
              ‖hardySectorGradient S (w.D.level n) k a x‖ ^ 2) μ := by
      let D := hardySectorGradient S (w.D.level n) k a
      refine ((L2_integrable_norm_sq D).sub
        (PhysicalBoundary.integrable_indicator_coord_mul_norm_sq S hU D k)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, D]
      ring
    have hrewrite_I (I : Inside) :
        (∑ i : Fin (outerCount I.val),
          ∫ x in placementEvent U E_fam I,
            ‖hardySectorGradient S (w.D.level n)
              (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ) =
        ∫ x, (placementEvent U E_fam I).indicator
          (fun x => ∑ i : Fin (outerCount I.val),
            ‖hardySectorGradient S (w.D.level n)
              (placementChart I (Sum.inr i)) a x‖ ^ 2) x ∂μ := by
      rw [integral_indicator (hmI I),
        integral_finsetSum _ fun i _ =>
          (L2_integrable_norm_sq
            (hardySectorGradient S (w.D.level n)
              (placementChart I (Sum.inr i)) a)).integrableOn]
    simp_rw [hrewrite_I]
    rw [← integral_finsetSum _ fun I _ => hint_lhs I,
      ← integral_finsetSum _ fun k _ => hint_rhs k]
    refine integral_mono
      (integrable_finsetSum _ fun I _ => hint_lhs I)
      (integrable_finsetSum _ fun k _ => hint_rhs k) fun x =>
        w.exterior_placement_pointwise_le n a x
  have hrI_sum_le :
      (∑ I : Inside, rI I) ≤
        (w.D.kinForm (w.D.level n) - inside) + B_occ * ‖w.D.level n‖ ^ 2 := by
    have hexpand :
        (∑ I : Inside, rI I) =
          B_occ * (∑ I : Inside, ∫ x in placementEvent U E_fam I, ‖w.D.level n x‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ I : Inside, ∑ i : Fin (outerCount I.val),
            ∫ x in placementEvent U E_fam I,
              ‖hardySectorGradient S (w.D.level n)
                (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ := by
      dsimp only [rI, B_occ]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_comm (f := fun (I : Inside) (a : Fin 3) => _)]
      ring
    rw [hexpand, ← PhysicalBoundary.CalibratedWindow.exterior_level_kinetic_eq w n, add_comm]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (PhysicalBoundary.CalibratedWindow.placement_level_mass_sum_le w n) hB_nn)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hext_axis a) (by norm_num)
  rw [tsum_fintype]
  exact hsum_I.trans (ENNReal.ofReal_le_ofReal hrI_sum_le)

end ThermalCrystals.Ground
