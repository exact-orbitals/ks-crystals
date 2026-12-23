module

public import ThermalCrystals.Ground.OneHoleTraceCount
public import ThermalCrystals.Ground.OneTagTrace

/-! # Mass of a one-hole harmonic trace on an event

The trace is the value at the centre of a profile with a `3/2` modulus of continuity. Averaging
over a ball of radius `s` bounds the mass of the trace on a set of spectator configurations by
`s ^ 3` plus `s ^ (-(2k+3))` times a ground expectation. The observable in that expectation need
only be at least one when the tag lies in the ball and the spectators lie in the set.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport

/-- A value approximated to order `3/2` by a profile is bounded by the average of the profile. -/
private theorem enorm_sq_le_ball_average {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    {v : MixedSobolev.PartialWaveSpace k → H} (z : H) {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s)
    (h : ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 s)),
      ‖v X - z‖ ≤ A * ‖X‖ ^ (3 / 2 : ℝ)) :
    ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2 * s ^ 3) +
      (volume (ball (0 : MixedSobolev.PartialWaveSpace k) s))⁻¹ *
        (2 * ∫⁻ X in ball (0 : MixedSobolev.PartialWaveSpace k) s, ‖v X‖ₑ ^ 2) := by
  let V := volume (ball (0 : MixedSobolev.PartialWaveSpace k) s)
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 hs).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hpt : ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 s)),
      ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2 * s ^ 3) + 2 * ‖v X‖ₑ ^ 2 := by
    filter_upwards [h, ae_restrict_mem measurableSet_ball] with X hX hIn
    have hb : ‖v X - z‖ ≤ A * s ^ (3 / 2 : ℝ) := hX.trans (by
      have := (mem_ball_zero_iff.mp hIn).le
      gcongr)
    have hsq : (s ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = s ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hr : ‖z‖ ^ 2 ≤ 2 * A ^ 2 * s ^ 3 + 2 * ‖v X‖ ^ 2 := by
      have htri : ‖z‖ ≤ ‖v X‖ + ‖v X - z‖ := by
        calc
          ‖z‖ = ‖v X - (v X - z)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      have hd := pow_le_pow_left₀ (norm_nonneg (v X - z)) hb 2
      rw [mul_pow, hsq] at hd
      nlinarith only [hd, pow_le_pow_left₀ (norm_nonneg z) htri 2,
        sq_nonneg (‖v X‖ - ‖v X - z‖)]
    have hof := ENNReal.ofReal_le_ofReal hr
    rwa [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm] at hof
  have hint := lintegral_mono_ae hpt
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const,
    Measure.restrict_apply_univ, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top] at hint
  change ‖z‖ₑ ^ 2 * V ≤ _ * V + _ at hint
  calc
    ‖z‖ₑ ^ 2 = V⁻¹ * (‖z‖ₑ ^ 2 * V) := by
      rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, mul_one]
    _ ≤ V⁻¹ * (ENNReal.ofReal (2 * A ^ 2 * s ^ 3) * V + _) := mul_le_mul' le_rfl hint
    _ = _ := by
      rw [mul_add, mul_comm V⁻¹ (_ * V), mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, mul_one]

/-- Near the centre the lifted profile agrees with its harmonic trace to order `3/2`, uniformly in
the supercell and the ground ensemble. -/
theorem oneHole_profile_sub_trace_le {Λ : Lattice}
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (k : ℕ) :
    ∃ (R A : ℝ) (L₀ : ℕ), 0 < R ∧ R ≤ oneHolePhysRadius Λ δ ∧ 0 ≤ A ∧
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
        ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 R)),
          ‖oneHoleMaskedLiftedProfile E c Z δ k a X - oneHoleMaskedTrace E c Z δ k a‖ ≤
            A * ‖X‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨r_lift, C_K, _, _, L₀, hr, _, _, _, _, hData⟩ := one_tag_trace_jet M c ρ_c Z δ hc hδ k
  obtain ⟨A₀, _, hReadout⟩ := oneHole_column_trace_of_radial_jet k
  let R := min (r_lift / 2) (oneHolePhysRadius Λ δ)
  have hRlift : R < r_lift := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨R, Real.sqrt (A₀ * C_K), L₀, lt_min (by linarith) (oneHolePhysRadius_pos Λ hδ),
    min_le_right _ _, Real.sqrt_nonneg _, ?_⟩
  intro l hl hL E a
  obtain ⟨_, _, _, J, hJ, hRadial, hProfile, hZero, hNorm, _⟩ := hData l hl hL E a
  have hPoint := (hReadout E c hc.charge_nonneg hδ a J r_lift R C_K hRlift
    hJ hRadial hProfile hZero hNorm).1
  obtain ⟨hCont, hRep⟩ := sobolevEmbed_continuous_ae hJ (show 2 * k + 3 < 2 * (k + 4) by omega)
  have hAgreement := hilbertRep_eqOn_of_continuousOn isOpen_ball hCont.continuousOn (by
    filter_upwards [hProfile, hRep] with X hX hY hIn
    exact (hX hIn).symm.trans hY.symm)
  filter_upwards [ae_restrict_of_ae hProfile, ae_restrict_of_ae hRep,
    ae_restrict_mem measurableSet_ball] with X hX hY hIn
  have hIn' := ball_subset_ball hRlift.le hIn
  rw [← hX hIn', ← hY, ← hAgreement hIn']
  exact hPoint X (ball_subset_closedBall hIn)

/-- Mass of the harmonic trace on a set `A` of spectator configurations. If a permutation-invariant
observable `Φ` of the full configuration is at least one whenever the tag lies in the ball of
radius `s` about the centre and the spectators lie in `A`, then the mass is at most
`C s ^ 3 + C s ^ (-(2k+3)) E Φ`. -/
theorem oneHole_trace_event_le {Λ : Lattice}
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (k : ℕ) :
    ∃ (R C : ℝ) (L₀ : ℕ), 0 < R ∧ 0 ≤ C ∧
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1))
        {A : Set (ColumnIndex (spectators M l))} {Φ : SectorConfig (M.q * l ^ 3) → ℝ≥0∞},
        MeasurableSet A → Measurable Φ →
        (∀ (σ : Equiv.Perm (Fin (M.q * l ^ 3))) X, Φ (X ∘ σ) = Φ X) →
        ∀ s : ℝ, 0 < s → s ≤ R →
        (∀ p ∈ A, ∀ x ∈ ball (0 : Phys) s, 1 ≤ Φ (tagJoin (particles_succ M hl)
          ((reducePosition (Λ.supercell l hl) (c + x), p.2.1), p.2.2))) →
        (∫⁻ p in A, ‖oneHoleMaskedTrace E c Z δ k a p‖ₑ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) ≤
          ENNReal.ofReal (C * s ^ 3) +
            ENNReal.ofReal (C / s ^ (2 * k + 3)) * ∫⁻ X, Φ X ∂E.configurationLaw := by
  obtain ⟨R, B, L₁, hR, hRρ, hB, hTrace⟩ := oneHole_profile_sub_trace_le M c hc hδ k
  obtain ⟨L₂, hFit⟩ := chartFits_supercell Λ (oneHolePhysRadius Λ δ)
  let κ := twoHoleKappa Z k
  let V := (volume : Measure (MixedSobolev.PartialWaveSpace k)).real (ball 0 1)
  let G := (partialWaveArea k).toReal * Real.exp (κ * R) ^ 2
  have hκ : 0 ≤ κ := oneHoleCuspRate_nonneg hc.charge_nonneg k
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hG : 0 ≤ G := by positivity
  let C := 2 * B ^ 2 + 2 * G / V
  have hC : 0 ≤ C := by positivity
  refine ⟨R, C, max L₁ L₂, hR, hC, ?_⟩
  intro l hl hL E a A Φ hA hΦ hPerm s hs hsR hOne
  let S := Λ.supercell l hl
  let n := spectators M l
  let μ := columnMeasure S n
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  let g := A.indicator (fun _ : ColumnIndex n => (1 : ℝ))
  let P := spectatorMul S n g
  have hFit' : ChartFits S (oneHolePhysRadius Λ δ) := hFit l hl ((le_max_right _ _).trans hL)
  have hg : Measurable g := measurable_const.indicator hA
  have hgB (p) : |g p| ≤ 1 := by by_cases hp : p ∈ A <;> simp [g, hp]
  have hP : ‖P‖ ≤ 1 := norm_spectatorMul_le hg zero_le_one hgB
  have hMassP (v : ColumnSpace S n) : ‖P v‖ₑ ^ 2 = ∫⁻ p in A, ‖v p‖ₑ ^ 2 ∂μ := by
    rw [enorm_sq_spectatorMul _ hg hgB, ← lintegral_indicator hA]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ A <;> simp [g, hp]
  have hAvg := enorm_sq_le_ball_average (P (oneHoleMaskedTrace E c Z δ k a)) hB hs
    (v := fun X => P (oneHoleMaskedLiftedProfile E c Z δ k a X)) (by
      filter_upwards [(hTrace l hl ((le_max_left _ _).trans hL) E a).filter_mono
        (ae_mono (Measure.restrict_mono (ball_subset_ball hsR) le_rfl))] with X hX
      rw [← map_sub]
      exact ((P.le_of_opNorm_le hP _).trans_eq (one_mul _)).trans hX)
  have hLift : (∫⁻ X in ball (0 : MixedSobolev.PartialWaveSpace k) s,
      ‖P (oneHoleMaskedLiftedProfile E c Z δ k a X)‖ₑ ^ 2) ≤
      ENNReal.ofReal G * ∫⁻ X, Φ X ∂E.configurationLaw := by
    refine (gauged_harmonic_lift_weighted_mass_le (E.chartColumn_stronglyMeasurable c) (P.comp b)
      hκ (chartColumn_memLp_on_ball E c hs.le fun v hv =>
        hFit' v (hv.trans (hsR.trans hRρ))) k a).trans ?_
    refine mul_le_mul' ?_ ?_
    · dsimp only [G]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (partialWaveArea_ne_top k), ENNReal.ofReal_pow (Real.exp_pos _).le]
      gcongr
    · refine le_trans ?_ (oneHole_masked_chart_le_configurationLaw hδ E hFit' c hΦ hPerm)
      refine le_trans (setLIntegral_mono' measurableSet_ball fun x hx => ?_)
        (lintegral_mono_set (ball_subset_ball (hsR.trans hRρ)))
      change ‖P (b (E.chartColumn c x))‖ₑ ^ 2 ≤ _
      rw [hMassP]
      refine le_trans (setLIntegral_mono' hA fun p hp => ?_) (setLIntegral_le_lintegral A _)
      exact le_mul_of_one_le_left' (hOne p hp x hx)
  have hVol : volume (ball (0 : MixedSobolev.PartialWaveSpace k) s) = ENNReal.ofReal (V * s ^ (2 * k + 3)) := by
    have hDim : Module.finrank ℝ (MixedSobolev.PartialWaveSpace k) = 2 * k + 3 := by simp [MixedSobolev.PartialWaveSpace]
    rw [Measure.addHaar_ball_of_pos _ _ hs, hDim, ENNReal.ofReal_mul hV.le, mul_comm]
    congr 1
    exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [← hMassP]
  refine hAvg.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hq : 0 < V * s ^ (2 * k + 3) := by positivity
    calc
      _ ≤ (ENNReal.ofReal (V * s ^ (2 * k + 3)))⁻¹ *
          (2 * (ENNReal.ofReal G * ∫⁻ X, Φ X ∂E.configurationLaw)) := by
        rw [hVol]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hLift)
      _ = ENNReal.ofReal (2 * G / V / s ^ (2 * k + 3)) * ∫⁻ X, Φ X ∂E.configurationLaw := by
        have hd : 0 < s ^ (2 * k + 3) := pow_pos hs _
        have he : 2 * G / V / s ^ (2 * k + 3) = (V * s ^ (2 * k + 3))⁻¹ * (2 * G) := by
          field_simp
        rw [he, ENNReal.ofReal_mul (inv_nonneg.mpr hq.le), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_ofNat]
        ring
      _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end ThermalCrystals.Ground
