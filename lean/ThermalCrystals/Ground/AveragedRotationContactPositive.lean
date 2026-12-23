module

public import ThermalCrystals.Ground.AveragedRotationTrialContact
public import ThermalCrystals.Ground.CutoffTrialCount

/-! # Positivity of the contact of the cut-off trial

The contact estimate and local neutrality of the trial give a lower bound of order `D ^ 3`. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Spectator Transport SmoothMultiplier FieldWeightedJets LocalEnergy

set_option maxHeartbeats 1400000 in
/-- If the cutoff keeps half of the mass, the normalized trial satisfies the count and
neutrality bounds. The count constant does not depend on the cutoff constant `K`. -/
private theorem trialColumnBounds_of_half_mass {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c)
    {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hSupp : ∀ x, ψ x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 1)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hOne : ∀ s, s ≤ 1 → χ s = 1) (hOff : ∀ s, 2 ≤ s → χ s = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ K : ℝ, 0 < K →
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ D : ℝ, 1 ≤ D → ∀ᶠ j in atTop,
      let l := T.G.size j
      let hl := T.G.size_pos j
      let E := T.G.ensemble j
      let S := Λ.supercell l hl
      let n := spectators M l
      let w := normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
      let F := fun p : ColumnIndex n => restoredFieldEnergy E T.η T.a D c p.2.2
      let v := normalizeColumn (spectatorMul S n (fun p => χ (F p / (K * D ^ 3))) w)
      ENNReal.ofReal (1 / 2 : ℝ) ≤ ∫⁻ p in {p | F p ≤ K * D ^ 3}, ‖w p‖ₑ ^ 2
        ∂columnMeasure S n →
      TrialColumnBounds E c ψ D B C v := by
  obtain ⟨A, hA, hCount⟩ := normalizedTrace_count_sq_eventually M c T.centre
    T.hδ T.m T.G T.i T.hκ T.floor
  have hB : 0 ≤ 16000 * A := by positivity
  refine ⟨16000 * A, hB, ?_⟩
  intro K hK
  have hχabs (s : ℝ) : |χ s| ≤ 1 := by
    rw [abs_of_nonneg (hRange s).1]
    exact (hRange s).2
  obtain ⟨C, hC, hTrial⟩ := cutoff_count_neutrality M T.η T.hη T.hs
    T.sep T.ha_s hK hA hψ hSupp χ hχ hχabs hOne hOff
  refine ⟨C, hC, ?_⟩
  intro D hD
  obtain ⟨L, hFit⟩ := chartFits_supercell Λ (2 * D)
  filter_upwards [T.G.size_tendsto.eventually_ge_atTop L, hCount] with j hj hCountj
  intro l hl E S n w F v hGood
  have hChart : ChartFits S (2 * D) := hFit l hl hj
  have haD : T.a ≤ 2 * D := by linarith [T.har, T.hr1]
  let J : (Fin n → Cell × Fin 2) → ℝ := restoredFieldEnergy E T.η T.a D c
  have hJ : Measurable J := restoredFieldEnergy_measurable E T.η T.a D c
  have hπ : Measurable (fun p : ColumnIndex n => p.2.2) := measurable_snd.comp measurable_snd
  have hSet : MeasurableSet {q | J q ≤ K * D ^ 3} := measurableSet_le hJ measurable_const
  have hRet : ENNReal.ofReal (1 / 2 : ℝ) ≤ columnLaw S w {q | J q ≤ K * D ^ 3} := by
    rw [columnLaw, Measure.map_apply hπ hSet, withDensity_apply _ (hπ hSet)]
    exact hGood
  obtain ⟨z, hm, hz, hn, hNeutral⟩ :=
    hTrial l hl E c D hD haD hChart w hRet hCountj
  have hzEq : z = spectatorMul S n (fun p => χ (J p.2.2 / (K * D ^ 3))) w :=
    trialColumn_eq_spectatorMul
      (hχ.comp ((hJ.comp hπ).div_const _)) (fun p => hχabs _) hm hz
  subst z
  refine ⟨hChart, ?_, hNeutral⟩
  refine le_trans ?_ hn
  refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
  exact electronCount_mono
    (LocalEnergy.torusBall_mono S (c := c) (c' := c) (R := 2 * D) (R' := 2 * D + T.a)
      (by rw [dist_self]; linarith [T.hη.radius_pos])) q

private theorem spectator_background_bounds {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) (j : ℕ) :
    (M.q / Λ.vol) / 2 ≤
      (supercellCharge M (T.G.size j) - 1) / (Λ.supercell (T.G.size j) (T.G.size_pos j)).vol ∧
    (supercellCharge M (T.G.size j) - 1) / (Λ.supercell (T.G.size j) (T.G.size_pos j)).vol ≤
      M.q / Λ.vol := by
  let l := T.G.size j
  let hl := T.G.size_pos j
  let S := Λ.supercell l hl
  have hn : 1 ≤ spectators M l := by
    change 1 ≤ spectators M (T.G.size j)
    calc
      1 ≤ (spectators M (T.G.size j) - 1) + 1 :=
        Nat.succ_le_succ (Nat.zero_le _)
      _ = _ := (T.hn j).symm
  have hcharge : (2 : ℝ) ≤ supercellCharge M l := by
    have hn' : (1 : ℝ) ≤ spectators M l := by exact_mod_cast hn
    rw [spectators_eq_charge_sub_one M l hl] at hn'
    linarith
  rw [← supercell_ionDensity M l hl]
  have hv : 0 < S.vol := vol_pos S
  constructor
  · rw [div_div, div_le_div_iff₀ (mul_pos hv (by norm_num)) hv]
    have hs : supercellCharge M l ≤ (supercellCharge M l - 1) * 2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hs hv.le]
  · exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hv.le

private theorem contact_weight_integrable {c : Phys} {D : ℝ} {ψD ρv : Phys → ℝ}
    (hD : 0 < D) (hBall : IntegrableOn ρv (ball c (2 * D)))
    (hψm : Measurable ψD) (hρm : Measurable ρv) (hRange : ∀ x, 0 ≤ ψD x ∧ ψD x ≤ 1)
    (hSupp : ∀ x ∉ {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}, ψD x = 0) :
    Integrable (fun x => ψD x * ρv x) := by
  have hDom : Integrable ((ball c (2 * D)).indicator (fun x => ‖ρv x‖)) :=
    (integrable_indicator_iff measurableSet_ball).mpr hBall.norm
  apply hDom.mono' (hψm.mul hρm).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖ψD x * ρv x‖ ≤ (ball c (2 * D)).indicator (fun y => ‖ρv y‖) x
  by_cases hx : x ∈ ball c (2 * D)
  · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (hRange x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hRange x).2
  · have ha : x ∉ {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2} := by
      intro h
      apply hx
      rw [mem_ball, dist_eq_norm]
      exact h.2.trans (by linarith)
    rw [hSupp x ha, zero_mul, norm_zero, Set.indicator_of_notMem hx]

private theorem contact_small_time {cap A ε : ℝ} (hcap : 0 < cap) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ cap ∧ A * t ^ (1 / 8 : ℝ) ≤ ε := by
  have hpow : Tendsto (fun t : ℝ => t ^ (1 / 8 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t ^ (1 / 8 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).continuousAt
    simpa only [Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] using
      h.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), A * t ^ (1 / 8 : ℝ) < ε :=
    (by simpa only [mul_zero] using hpow.const_mul A :
      Tendsto (fun t : ℝ => A * t ^ (1 / 8 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0)).eventually_lt_const hε
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  have hu₀ : 0 < u := Set.mem_Ioi.mp hu
  let t := min (u / 2) cap
  have ht : 0 < t := lt_min (half_pos hu₀) hcap
  have htu : t < u := (min_le_left _ _).trans_lt (half_lt_self hu₀)
  exact ⟨t, ht, min_le_right _ _, (hsub ⟨ht, htu⟩).le⟩

private theorem contact_large_scale {C E ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, C * D ^ (2 : ℕ) ≤ ε * D ^ (3 : ℕ) ∧
      E * D ^ (14 / 5 : ℝ) ≤ ε * D ^ (3 : ℕ) := by
  have hInv : Tendsto (fun D : ℝ => D⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hFrac : Tendsto (fun D : ℝ => D ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hc : ∀ᶠ D : ℝ in atTop, C * D⁻¹ < ε :=
    (by simpa only [mul_zero] using hInv.const_mul C :
      Tendsto (fun D : ℝ => C * D⁻¹) atTop (𝓝 0)).eventually_lt_const hε
  have he : ∀ᶠ D : ℝ in atTop, E * D ^ (-(1 / 5 : ℝ)) < ε :=
    (by simpa only [mul_zero] using hFrac.const_mul E :
      Tendsto (fun D : ℝ => E * D ^ (-(1 / 5 : ℝ))) atTop (𝓝 0)).eventually_lt_const hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hc, he] with D hD hcD heD
  constructor
  · have h := mul_le_mul_of_nonneg_right hcD.le (pow_nonneg hD.le 3)
    have hpow : D⁻¹ * D ^ (3 : ℕ) = D ^ (2 : ℕ) := by field_simp [hD.ne']
    rwa [mul_assoc, hpow] at h
  · have h := mul_le_mul_of_nonneg_right heD.le (pow_nonneg hD.le 3)
    have hpow : D ^ (-(1 / 5 : ℝ)) * D ^ (3 : ℕ) = D ^ (14 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hD]
      norm_num
    rwa [mul_assoc, hpow] at h
set_option maxHeartbeats 2000000 in
/-- Fix the time `t` small, then `D` large. The local neutrality of the trial makes the background
term at least a constant times `D ^ 3`, and the errors of the contact estimate are smaller, so the
charge-weighted contact at the nuclei of the ball of radius `3 * D` is at least `ν * D ^ 3`. -/
theorem cutoffTrial_contact_positive {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψR : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hSupp : ∀ x, ψ x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 1)
    (hψMass : 0 < ∫ x, ψ x)
    {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y)
    (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hOne : ∀ s ≤ 1, χ s = 1) (hOff : ∀ s, 2 ≤ s → χ s = 0)
    {Bχ : ℝ} (hχ' : ∀ s, |deriv χ s| ≤ Bχ)
    {G₁ : Cell → ℝ} (hG₁ : IsPeriodicGreen Λ G₁) (g₁ : GreenLocalRepresentative Λ G₁)
    {b r₀ Cw Ccut Cmass : ℝ} (hb : 0 < b) (hbr : b < r₀) (hCw : 0 ≤ Cw)
    (hCcut : 0 ≤ Ccut) (hCmass : 0 < Cmass) :
    ∃ K t ν : ℝ, 0 < K ∧ 0 < t ∧ t ≤ 1 ∧ 0 < ν ∧
      ∀ᶠ D : ℝ in atTop, ∀ᶠ j in atTop,
      let l := T.G.size j
      let hl := T.G.size_pos j
      let E := T.G.ensemble j
      let S := Λ.supercell l hl
      let n := spectators M l
      let w := normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
      let F := fun p : ColumnIndex n => restoredFieldEnergy E T.η T.a D c p.2.2
      let v := normalizeColumn (spectatorMul S n (fun p => χ (F p / (K * D ^ 3))) w)
      let ψD := fun x : Phys => ψ (D⁻¹ • (x - c))
      let ℓ := D ^ (4 / 5 : ℝ)
      let d := twistDisplacement ℓ t f
      ∀ ρw : Cell → ℝ, IsColumnDensity S w ρw →
      NuclearHolder M S c (3 * D) ρw Cw (1 / 8 : ℝ) r₀ →
      ∃ ρ : Cell → ℝ, Measurable ρ ∧ IsColumnDensity S v ρ ∧
      ∀ (g : GreenLocalRepresentative S E.cell.green), g.value = E.greenRep →
      let ρv := fun x : Phys => ρ (reducePosition S x)
      let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
      2 * D ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2) →
      (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ‖d z‖ ≤ t) →
      IntegrableOn (fun z => ‖d z‖ ^ 2) (ball (0 : Phys) 1) →
      (Cmass * t ^ 2 ≤ ∫ z in ball (0 : Phys) 1, ‖d z‖ ^ 2) →
      (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ x ∂(volume : Measure Phys),
        ψD x * ρv x ≠ 0 → 0 < ‖d z‖ → IsRegularPoint M l hl c x ‖d z‖) →
      (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ x ∂(volume : Measure Phys),
        ψD x * ρv x ≠ 0 → ‖x - c‖ + ‖d z‖ ≤ 3 * D) →
      (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂rotationHaar, ∀ x,
        |ψD (x - ℓ • rotationAction ω z) - ψD x| ≤ Ccut * (ℓ / D) ∧
        (x ∉ annulus → ψD (x - ℓ • rotationAction ω z) = ψD x)) →
      ν * D ^ 3 ≤ ∑ i ∈ nucleiBall M c (3 * D), M.charge i.1 * ρw (reducePosition S (crystalNucleus M i)) := by
  have hr₀ : 0 ≤ r₀ := hb.le.trans hbr.le
  obtain ⟨B, hB, hPhysical⟩ := trialColumnBounds_of_half_mass T
    hψ hSupp χ hχ.continuous.measurable hRange hOne hOff
  obtain ⟨K, Ctrial, Ccharge, Cpot, hK, _, _, _, hContact⟩ :=
    cutoffTrial_averaged_contact T hψ hψR hSupp hf hrad hoff
      χ hχ hRange hOne hOff hχ' hG₁ g₁ hb hr₀ hCw hB
      (show 0 ≤ 2 * Cw by positivity)
  obtain ⟨C, hC, hTrial⟩ := hPhysical K hK
  let ion : ℝ := M.q / Λ.vol
  let P : ℝ := (ion / 2) ^ 2 * ∫ x, ψ x
  have hIon : 0 < ion := div_pos (by exact_mod_cast M.q_pos) (vol_pos Λ)
  have hP : 0 < P := mul_pos (sq_pos_of_pos (half_pos hIon)) hψMass
  have hε : 0 < P / 4 := div_pos hP (by norm_num)
  let cap := min T.a (min 1 (r₀ - b))
  have hcap : 0 < cap := lt_min T.hη.radius_pos (lt_min zero_lt_one (sub_pos.mpr hbr))
  obtain ⟨t, ht, htCap, htSmall⟩ :=
    contact_small_time (A := (2 * Cw) * Ccharge) hcap hε
  have htA : t ≤ T.a := htCap.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbt : b + t ≤ r₀ := by
    have htr : t ≤ r₀ - b := htCap.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let Eerr := ((Ctrial + (volume : Measure Phys).real (ball 0 1) * (2 * Ccut * Cpot)) /
    ((2 * Real.pi / 3) * Cmass)) * t⁻¹ ^ 2
  refine ⟨K, t, P / 8, hK, ht, ht1, div_pos hP (by norm_num), ?_⟩
  filter_upwards [hContact t ht htA ht1, eventually_ge_atTop (1024 : ℝ),
    eventually_ge_atTop b, eventually_ge_atTop (8 * t),
    contact_large_scale (C := ion * C) (E := Eerr) hε] with D hContactD hDlarge hbD htD hErr
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 1024).trans hDlarge
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  filter_upwards [hContactD, hTrial D hD] with j hContactj hTrialj
  intro l hl E S n w F v ψD ℓ d ρw hρw hHolder
  obtain ⟨hGood, hApply⟩ := hContactj
  have hTrialExact : TrialColumnBounds E c ψ D B C v := hTrialj hGood
  have hwSym : ColumnNormSymm S w :=
    columnNormSymm_smul _ (columnSpectatorAntisymm_oneHoleMaskedTrace E c
      (centreCharge M c) T.δ T.m (T.i j))
  have hT : 0 < K * D ^ 3 := mul_pos hK (pow_pos hD₀ _)
  obtain ⟨ρ, hρ, hρm, _, hρvm, hρv, hTrace, hComparison⟩ :=
    cutoffTrial_density M E (T.hn j) w hwSym ρw hρw T.η T.a c
      hr₀ hHolder χ hχ.continuous.measurable hRange hOne hT hGood
  refine ⟨ρ, hρm, hρ, ?_⟩
  intro g hg ρv annulus hChart hd hMomentInt hMoment hRegular hSupport hCutoff
  obtain ⟨hBall, hMass⟩ := trial_ball_mass_of_column_count v ρ hρ hρm c hTrialExact.fit
    (by positivity : 0 ≤ 2 * D) (mul_nonneg hB (pow_nonneg hD₀.le 3)) hTrialExact.count_le
  obtain ⟨hψm, hψRange, hψSupp, _, _⟩ :=
    scaledCutoff_properties c hD₀ (scaledCutoff_scale_le_quarter hDlarge) ψ hψ hψR hSupp
  have hW := contact_weight_integrable hD₀ hBall hψm hρvm hψRange hψSupp
  have hContactBound := hApply ρ hρm hρ g hg (fun x => ρw (reducePosition S x))
    (Ccut := Ccut) (Cmass := Cmass) hCcut hCmass hbt hbD
    (by linarith only [htD] : t ≤ D / 8) hChart hρv hBall hMass hW
    hTrace hComparison hd hMomentInt hMoment hRegular hSupport hCutoff
  let background := (supercellCharge M l - 1) / S.vol
  have hBackground : ion / 2 ≤ background ∧ background ≤ ion := spectator_background_bounds T j
  have hBackground₀ := (half_pos hIon).le.trans hBackground.1
  have hNeutralAbs :
      |(∫ x, ψD x * ρv x) - background * (D ^ 3 * ∫ x, ψ x)| ≤ C * D ^ 2 :=
    hTrialExact.neutral ρ hρ
  have hNeutral := (abs_le.mp hNeutralAbs).1
  have hNeutral' : background * (D ^ 3 * ∫ x, ψ x) - C * D ^ 2 ≤ ∫ x, ψD x * ρv x := by
    linarith only [hNeutral]
  have hLower := mul_le_mul_of_nonneg_left hNeutral' hBackground₀
  have hMain : P * D ^ 3 ≤ background * (background * (D ^ 3 * ∫ x, ψ x)) := by
    have hSq := pow_le_pow_left₀ (half_pos hIon).le hBackground.1 2
    have h := mul_le_mul_of_nonneg_right hSq (mul_nonneg (pow_nonneg hD₀.le 3) hψMass.le)
    dsimp [P]
    convert h using 1 <;> ring
  have hSurface : background * (C * D ^ 2) ≤ (P / 4) * D ^ 3 :=
    (mul_le_mul_of_nonneg_right hBackground.2 (mul_nonneg hC (sq_nonneg D))).trans
      (by simpa only [mul_assoc] using hErr.1)
  have hVariation : ((2 * Cw) * Ccharge) * t ^ (1 / 8 : ℝ) * D ^ 3 ≤ (P / 4) * D ^ 3 :=
    mul_le_mul_of_nonneg_right htSmall (pow_nonneg hD₀.le 3)
  change background * (∫ x, ψD x * ρv x) ≤
    2 * (∑ i ∈ nucleiBall M c (3 * D), M.charge i.1 * ρw (reducePosition S (crystalNucleus M i))) +
      ((2 * Cw) * Ccharge) * t ^ (1 / 8 : ℝ) * D ^ 3 + Eerr * D ^ (14 / 5 : ℝ) at hContactBound
  nlinarith only [hContactBound, hLower, hMain, hSurface, hVariation, hErr.2]

end ThermalCrystals.Ground.AveragedRotation
