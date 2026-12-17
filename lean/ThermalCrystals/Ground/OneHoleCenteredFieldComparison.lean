import ThermalCrystals.Ground.OneHoleJetFieldStatements
import ThermalCrystals.Ground.FieldWeightedJetUniqueTag
import ThermalCrystals.Ground.GenericMultiplierSiteCharge

/-! The restored-ion amplitude on a centered one-hole patch is controlled by the
neutral field energy with the same smear, observation radius and column index. -/

noncomputable section
open MeasureTheory Metric Set
open scoped Convolution

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport SpectatorSymbol FieldWeightedJets
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative
open private norm_sub_sub_sq_le from ThermalCrystals.Ground.MaskedJetBudgetInterface

/-- The squared restored-ion amplitude is bounded by one plus the neutral patch
energy after reinserting the tag at the physical observation centre. The constant
is uniform in the supercell, ensemble, centre and column index. -/
theorem oneHole_centered_field_sq_le_neutral_patch {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {δ ρ : ℝ} (hη : GreenSmear ρ η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hρδ : 2 * ρ ≤ δ) (b : ℝ) :
    ∃ D ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
      (p : ColumnIndex (spectators M l)),
      let S := Λ.supercell l hl
      (E.oneHoleFieldFn η c b (fun i => (p.2.2 i).1)) ^ 2 ≤
        D * (1 + WardShell.fieldEnergy (closedBall 0 b)
          (fullSmearChart E.cell η
            (tagJoin (particles_succ M hl) ((cellPoint S c, p.2.1), p.2.2)) (toCoord S c))) := by
  obtain ⟨U, hU, single⟩ := uniform_singleCharge_fieldEnergy_le η hη hδ hsep hρδ b
  let W := closedBall (0 : Phys) b
  have hW : IsCompact W := isCompact_closedBall _ _
  let F := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile
  have hF : Continuous (fun v : Phys => ‖gradient F v‖) :=
    ((InnerProductSpace.toDual ℝ Phys).symm.continuous.comp
      ((bare_smear_smooth hη).continuous_fderiv (by simp))).norm
  obtain ⟨J, hJ⟩ := hW.bddAbove_image hF.continuousOn
  let B := (M.q : ℝ) * max 0 J
  let K := 3 * U + volume.real W * (3 * B ^ 2)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg (mul_nonneg (by norm_num) hU)
      (mul_nonneg ENNReal.toReal_nonneg (by positivity))
  refine ⟨3 + K, by positivity, ?_⟩
  intro l hl E c p S
  let G := E.cell.green
  let Z := twoHoleSiteCharge M l hl (greenProjection S c)
  let X := tagJoin (particles_succ M hl) ((cellPoint S c, p.2.1), p.2.2)
  let Xtag : List (ℝ × Cell) := [(-1, cellPoint S c)]
  let full (v : Phys) := neutralField S G η (chargeList M hl X) (greenProjection S (c + v))
  let self (v : Phys) := neutralField S G η Xtag (greenProjection S (c + v))
  let restored (t : Phys) := twoHoleRestoredIonic M l hl G η c Z t +
    neutralField S G η (electronCharges p.2.2) (greenProjection S t)
  let e := WardShell.fieldEnergy W (fullSmearChart E.cell η X (toCoord S c))
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hZ : 0 ≤ Z := twoHoleSiteCharge_nonneg M l hl _
  have hZq : Z ≤ (M.q : ℝ) := twoHoleSiteCharge_le_q M l hl _
  have ionic (v : Phys) (hv : v ∈ W) : ‖Z • gradient F v‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hZ]
    exact mul_le_mul hZq ((hJ (mem_image_of_mem _ hv)).trans (le_max_right 0 J))
      (norm_nonneg _) (Nat.cast_nonneg _)
  have row (v : Phys) : restored (c + v) = full v - -(Z • gradient F v) - self v := by
    change (neutralField S G η (clampedCharges M l hl) (greenProjection S (c + v)) +
        Z • gradient F (c + v - c)) +
        neutralField S G η (electronCharges p.2.2) (greenProjection S (c + v)) =
      neutralField S G η (chargeList M hl X) (greenProjection S (c + v)) -
        -(Z • gradient F v) - self v
    rw [add_sub_cancel_left, neutralField_chargeList_tagJoin M η hl E.cell.green_eq
      (cellPoint S c) p.2.1 p.2.2]
    dsimp only [self, Xtag]
    abel
  have pointwise (v : Phys) (hv : v ∈ W) :
      ‖restored (c + v)‖ ^ 2 ≤ 3 * ‖full v‖ ^ 2 + 3 * ‖self v‖ ^ 2 + 3 * B ^ 2 := by
    rw [row]
    exact norm_sub_sub_sq_le (full v) (-(Z • gradient F v)) (self v)
      (by simpa only [norm_neg] using ionic v hv)
  have hproj (v : Phys) : toCell (toCoord S c + toCoord S v) = greenProjection S (c + v) := by
    change toCell (toCoordCLM S c + toCoordCLM S v) = toCell (toCoordCLM S (c + v))
    rw [map_add]
  have chart (Y : List (ℝ × Cell)) :
      (∫ v in W, ‖neutralField S G η Y (greenProjection S (c + v))‖ ^ 2) =
        WardShell.fieldEnergy W (smearChart S G η Y (toCoord S c)) := by
    unfold WardShell.fieldEnergy
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change ‖neutralField S G η Y (greenProjection S (c + v))‖ ^ 2 =
      ‖gradient (fun r => smearedPotential S G η Y (toCell (toCoord S c + toCoord S r))) v‖ ^ 2
    have hG : IsPeriodicGreen S G := E.cell.green_eq
    rw [smeared_chart_gradient S hG η Y (toCoord S c) v, norm_neg, hproj v]
  have fullEnergy : (∫ v in W, ‖full v‖ ^ 2) = e :=
    chart (chargeList M hl X)
  have selfEnergy : (∫ v in W, ‖self v‖ ^ 2) ≤ U :=
    (chart Xtag).trans_le (single l hl E.cell.green_eq (cellPoint S c) (toCoord S c) 0)
  have hshift : Continuous (fun v : Phys => c + v) := continuous_const.add continuous_id
  have hprojCont := (greenProjection_openQuotient S).continuous
  have hiFull : IntegrableOn (fun v => ‖full v‖ ^ 2) W volume :=
    (((neutralField_continuous S E.cell.green_eq η (chargeList M hl X)).comp
      (hprojCont.comp hshift)).norm.pow 2).continuousOn.integrableOn_compact hW
  have hiSelf : IntegrableOn (fun v => ‖self v‖ ^ 2) W volume :=
    (((neutralField_continuous S E.cell.green_eq η Xtag).comp
      (hprojCont.comp hshift)).norm.pow 2).continuousOn.integrableOn_compact hW
  have hrestored : Continuous restored :=
    (twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).continuous.add
      ((neutralField_continuous S E.cell.green_eq η (electronCharges p.2.2)).comp hprojCont)
  have hiRestored : IntegrableOn (fun v => ‖restored (c + v)‖ ^ 2) W volume :=
    ((hrestored.comp hshift).norm.pow 2).continuousOn.integrableOn_compact hW
  have iFull : Integrable (fun v => 3 * ‖full v‖ ^ 2) (volume.restrict W) :=
    Integrable.const_mul hiFull 3
  have iSelf : Integrable (fun v => 3 * ‖self v‖ ^ 2) (volume.restrict W) :=
    Integrable.const_mul hiSelf 3
  have iPair : Integrable (fun v => 3 * ‖full v‖ ^ 2 + 3 * ‖self v‖ ^ 2) (volume.restrict W) :=
    iFull.add iSelf
  have iConst : Integrable (fun _ : Phys => 3 * B ^ 2) (volume.restrict W) :=
    integrableOn_const (μ := volume) (s := W) (C := 3 * B ^ 2) hW.measure_lt_top.ne
  have iTotal : IntegrableOn (fun v => 3 * ‖full v‖ ^ 2 + 3 * ‖self v‖ ^ 2 + 3 * B ^ 2)
      W volume := iPair.add iConst
  have energyBound : (∫ v in W, ‖restored (c + v)‖ ^ 2) ≤ 3 * e + K := by
    calc
      _ ≤ ∫ v in W, (3 * ‖full v‖ ^ 2 + 3 * ‖self v‖ ^ 2 + 3 * B ^ 2) :=
        setIntegral_mono_on hiRestored iTotal measurableSet_closedBall pointwise
      _ ≤ _ := by
        rw [integral_add iPair iConst, integral_add iFull iSelf,
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, fullEnergy]
        dsimp only [K]
        linarith only [selfEnergy]
  have moved : (c + ·) '' W = closedBall c b := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using mem_closedBall_zero_iff.mp hv
    · intro ht
      exact ⟨t - c, mem_closedBall_zero_iff.mpr
        (by simpa only [← dist_eq_norm] using mem_closedBall.mp ht), add_sub_cancel ..⟩
  have amplitude : (E.oneHoleFieldFn η c b (fun i => (p.2.2 i).1)) ^ 2 =
      1 + ∫ v in W, ‖restored (c + v)‖ ^ 2 := by
    unfold GroundCell.oneHoleFieldFn patchAmplitude
    simp only [Measure.restrict_empty, integral_zero_measure, add_zero]
    change (Real.sqrt (1 + ∫ t in closedBall c b, ‖restored t‖ ^ 2)) ^ 2 = _
    rw [Real.sq_sqrt (add_nonneg zero_le_one (integral_nonneg fun _ => sq_nonneg _)),
      ← moved, (measurePreserving_add_left (volume : Measure Phys) c).setIntegral_image_emb
        (measurableEmbedding_addLeft c)]
  change (E.oneHoleFieldFn η c b (fun i => (p.2.2 i).1)) ^ 2 ≤ (3 + K) * (1 + e)
  rw [amplitude]
  nlinarith only [energyBound, mul_nonneg hK he]

end ThermalCrystals.Ground
