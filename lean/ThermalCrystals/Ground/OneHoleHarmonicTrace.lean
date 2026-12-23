module

public import ThermalCrystals.Ground.OneHoleExteriorForm
public import ThermalCrystals.Ground.OneHoleAmbientJetLift
public import ThermalCrystals.Ground.OneTagTrace

/-! The one-tag jets in the shifted exterior form space give uniform asymptotics of harmonic traces
and convergence of the annular moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace

namespace ThermalCrystals.Ground



open Interacting

/-- **The trace of a harmonic component, uniformly in the supercell and the ground ensemble.** For
the masked trace `z` of degree `k` and radii `t ≤ t₀`:
1. `z` is bounded, lies in the form domain, and has bounded energy;
2. the continuous representative of the lifted profile differs from `z` by at most `C ‖X‖ ^ (3/2)`;
3. for almost every `t`, the radial moment differs from `t ^ k exp (-κ t) z` by at most
   `C t ^ (k + 3/2)`, for the smooth mask and for the sharp mask, and the energy of the normalized
   difference is at most `C_Q t`. -/
theorem oneHole_harmonic_trace_asymptotics :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ),
        ∃ (t₀ C C_Q C_H : ℝ) (L₀ : ℕ),
          0 < t₀ ∧ t₀ ≤ ρ_c ∧ 0 ≤ C ∧ 0 ≤ C_Q ∧ 0 ≤ C_H ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let κ := twoHoleKappa Z k
            let z := oneHoleMaskedTrace E c Z δ k a
            let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
            let b_sharp := oneHoleMask S n (reducePosition S c) (2 * (δ / (l : ℝ)))
            ‖z‖ ≤ C ∧
            SpectatorFormDomain E (reducePosition S c) z ∧
            |Transport.holeForm E (reducePosition S c) z| ≤ C_Q ∧
            (∀ X ∈ closedBall (0 : MixedSobolev.PartialWaveSpace k) t₀,
              ‖hilbertRep (oneHoleMaskedLiftedProfile E c Z δ k a) X - z‖ ≤
                C * ‖X‖ ^ (3 / 2 : ℝ)) ∧
            (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 t₀ →
              ‖b (oneHoleRadialMoment E c k a t) -
                  (t ^ k * Real.exp (-κ * t)) • z‖ ≤
                C * t ^ ((k : ℝ) + 3 / 2) ∧
              ‖b_sharp (oneHoleRadialMoment E c k a t) -
                  (t ^ k * Real.exp (-κ * t)) • b_sharp z‖ ≤
                C * t ^ ((k : ℝ) + 3 / 2) ∧
              (let d_t := ((t ^ k)⁻¹ * Real.exp (κ * t)) • b (oneHoleRadialMoment E c k a t) - z
               SpectatorFormDomain E (reducePosition S c) d_t ∧
               0 ≤ Transport.holeForm E (reducePosition S c) d_t + C_H * ‖d_t‖ ^ 2 ∧
               Transport.holeForm E (reducePosition S c) d_t + C_H * ‖d_t‖ ^ 2 ≤
                 C_Q * t)) := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨r, C_K, C_Q, C_H, L₀, hr, hrρ, hCK, hCQ, hCH, hData⟩ := one_tag_trace_jet M c ρ_c Z δ hc hδ k
  obtain ⟨s₀, Lf, hs₀, hForm⟩ := oneHole_shifted_form_realization M c δ hδ
  obtain ⟨A_K, -, hColumn⟩ := oneHole_column_trace_of_radial_jet k
  obtain ⟨A_Q, -, hEnergy⟩ := oneHole_form_trace_of_radial_jet k
  let t₀ := min (r / 2) 1
  have ht₀ : 0 < t₀ := lt_min (half_pos hr) zero_lt_one
  have ht₀r : t₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have ht₀1 : t₀ ≤ 1 := min_le_right _ _
  let shift := max C_H s₀
  let B := (∑ i ∈ Finset.range (k + 4), ((2 * k + 3 : ℕ) : ℝ) ^ i) *
    (C_Q + (shift - C_H) * C_K)
  let C := max (Real.sqrt C_K) (Real.sqrt (A_K * C_K))
  let D := max C_Q (A_Q * B)
  refine ⟨t₀, C, D, shift, max L₀ Lf, ht₀, ht₀r.le.trans hrρ,
    (Real.sqrt_nonneg _).trans (le_max_left _ _), hCQ.trans (le_max_left _ _),
    hCH.trans (le_max_left _ _), ?_⟩
  intro l hl hLarge E a
  obtain ⟨hzK, hzDomain, hzQ, J, hJ, hRadial, hProfile, hZero, hNorm, hLevels⟩ :=
    hData l hl ((le_max_left L₀ Lf).trans hLarge) E a
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  obtain ⟨Q⟩ := hForm l hl ((le_max_right L₀ Lf).trans hLarge) E g shift (le_max_right _ _)
  let S := Λ.supercell l hl
  let n := spectators M l
  let receiver := Interacting.reducePosition S c
  let width := δ / (l : ℝ)
  let z := oneHoleMaskedTrace E c Z δ k a
  let _ : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.rclikeToReal ℂ Q.Carrier
  let _ : SecondCountableTopology Q.Carrier :=
    oneHoleShiftedExteriorForm_secondCountable E g receiver width shift Q
  let _ : MeasurableSpace Q.Carrier := borel Q.Carrier
  let _ : BorelSpace Q.Carrier := ⟨rfl⟩
  let _ : MeasurableSpace (ColumnSpace S n) := borel (ColumnSpace S n)
  let _ : BorelSpace (ColumnSpace S n) := ⟨rfl⟩
  let I := Q.evaluation.restrictScalars ℝ
  have hI : MeasurableEmbedding I := I.continuous.measurableEmbedding Q.evaluation_injective
  let JQ (w : List (Fin (2 * k + 3))) (X : MixedSobolev.PartialWaveSpace k) := hI.invFun (J w X)
  have hShort : IsHilbertSobolevJet (k + 3) J := by
    simpa only [List.append_nil] using hJ.from_component (i := k + 3) [] (by simp)
  have hRange (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), J w X ∈ range I := by
    change ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), J w X ∈ range Q.evaluation
    rw [Q.range_eq]
    exact (hLevels w hw).1
  let shiftDiff := shift - C_H
  have hShiftDiff : 0 ≤ shiftDiff := sub_nonneg.mpr (le_max_left _ _)
  have hMassInt (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      Integrable (fun X => ‖J w X‖ ^ 2) (volume : Measure (MixedSobolev.PartialWaveSpace k)) :=
    (memLp_two_iff_integrable_sq_norm (hShort.memLp w hw).aestronglyMeasurable).mp
      (hShort.memLp w hw)
  have hEnergyEq (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      (fun X => ‖JQ w X‖ ^ 2) =ᵐ[(volume : Measure (MixedSobolev.PartialWaveSpace k))]
        fun X => (Transport.holeForm E receiver (J w X) + C_H * ‖J w X‖ ^ 2) +
          shiftDiff * ‖J w X‖ ^ 2 := by
    filter_upwards [hRange w hw] with X hX
    have hEval : Q.evaluation (JQ w X) = J w X := hI.leftInverse_invFun.rightInvOn_range hX
    rw [OneHoleJetTop.norm_sq_eq_holeForm E g receiver width shift Q, hEval]
    dsimp only [shiftDiff]
    ring
  have hLiftInt (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      Integrable (fun X => ‖JQ w X‖ ^ 2) (volume : Measure (MixedSobolev.PartialWaveSpace k)) :=
    ((hLevels w hw).2.1.add ((hMassInt w hw).const_mul shiftDiff)).congr (hEnergyEq w hw).symm
  obtain ⟨hJQ, hQK⟩ := oneHole_ambient_jet_lift (2 * k + 3) (k + 3) Q.Carrier (ColumnSpace S n)
    I hI J hShort hRange hLiftInt
  have hQNorm : hilbertJetNormSq JQ (k + 3) ≤ B := by
    unfold B
    apply hilbertJetNormSq_le_level_bound
    intro w hw
    rw [integral_congr_ae (hEnergyEq w hw),
      integral_add (hLevels w hw).2.1 ((hMassInt w hw).const_mul shiftDiff), integral_const_mul]
    have hMass : (∫ X : MixedSobolev.PartialWaveSpace k, ‖J w X‖ ^ 2) ≤ C_K := by
      calc
        _ = hardyJetIntegral J 0 (w ++ []) := by simp only [hardyJetIntegral, List.append_nil]
        _ ≤ hardyJetIntegral J (0 + w.length) [] := ShellRates.hardyJetIntegral_append_le J w [] 0
        _ ≤ hilbertJetNormSq J (k + 4) := hardyJetIntegral_le_hilbertJetNormSq J (by omega)
        _ ≤ C_K := hNorm
    exact add_le_add (hLevels w hw).2.2 (mul_le_mul_of_nonneg_left hMass hShiftDiff)
  obtain ⟨V, hV⟩ := hRadial
  have hQRadial : ∃ W : ℝ → Q.Carrier,
      JQ [] =ᵐ[(volume : Measure (MixedSobolev.PartialWaveSpace k))] fun X => W ‖X‖ :=
    ⟨hI.invFun ∘ V, hV.fun_comp hI.invFun⟩
  have hQProfile : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), X ∈ ball 0 r →
      Q.evaluation (JQ [] X) = oneHoleMaskedLiftedProfile E c Z δ k a X := by
    filter_upwards [hQK [] (by simp), hProfile] with X hX hP hBall
    exact hX.trans (hP hBall)
  have ⟨hQContinuous, hQRep⟩ :=
    sobolevEmbed_continuous_ae hJQ (show 2 * k + 3 < 2 * (k + 3) by omega)
  have hQZero : Q.evaluation (hilbertRep (JQ []) 0) = z := by
    have eq := (hilbertRep_map_clm I (JQ []) hQContinuous hQRep).symm.trans
      (hilbertRep_congr_ae (hQK [] (by simp)))
    exact (congrFun eq 0).trans hZero
  obtain ⟨hPoint, hColumns⟩ :=
    hColumn E c hc.charge_nonneg hδ a J r t₀ C_K ht₀r hJ ⟨V, hV⟩ hProfile hZero hNorm
  have hFormTrace := hEnergy E c Z δ a g shift Q JQ r t₀ B ht₀r ht₀1 hJQ hQRadial
    hQProfile hQZero hQNorm
  have hZ : ‖z‖ ≤ C := by
    have hz : ‖z‖ ≤ Real.sqrt C_K :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hCK])
    exact hz.trans (le_max_left _ _)
  refine ⟨hZ, hzDomain, hzQ.trans (le_max_left _ _), fun X hX => ?_, ?_⟩
  · exact (hPoint X hX).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · filter_upwards [hColumns, hFormTrace] with t hCol hFormT ht
    obtain ⟨_, hs, hh⟩ := hCol ht
    obtain ⟨hd, hf0, hf⟩ := hFormT ht
    have hPow : 0 ≤ t ^ ((k : ℝ) + 3 / 2) := Real.rpow_nonneg ht.1.le _
    have hEnlarge := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt C_K)
      (Real.sqrt (A_K * C_K))) hPow
    exact ⟨hs.trans hEnlarge, hh.trans hEnlarge, hd, hf0,
      hf.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1.le)⟩

private theorem abs_exp_neg_mul_sub_one_le (κ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.exp (-κ * t) - 1| ≤ (|κ| * Real.exp |κ|) * t := by
  by_cases hκ : 0 ≤ κ
  · have hnn : 0 ≤ κ * t := mul_nonneg hκ ht0
    have h1 : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - κ * t ≤ Real.exp (-κ * t) := by
      have := Real.add_one_le_exp (-κ * t)
      linarith
    have habs : |Real.exp (-κ * t) - 1| ≤ κ * t := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hexp : (1 : ℝ) ≤ Real.exp κ := Real.one_le_exp hκ
    rw [abs_of_nonneg hκ]
    calc
      |Real.exp (-κ * t) - 1| ≤ 1 * (κ * t) := by linarith
      _ ≤ Real.exp κ * (κ * t) := mul_le_mul_of_nonneg_right hexp hnn
      _ = (κ * Real.exp κ) * t := by ring
  · push Not at hκ
    let s := -κ * t
    have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
    have hs_le : s ≤ |κ| := by
      dsimp [s]
      rw [abs_of_neg hκ]
      nlinarith
    -- `1 - s ≤ exp (-s)`, multiplied by `exp s`
    have hmv : Real.exp s - 1 ≤ s * Real.exp s := by
      have hle := Real.add_one_le_exp (-s)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos s).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hexp_ge : (1 : ℝ) ≤ Real.exp s := Real.one_le_exp hs0
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
    have hexp_mono : Real.exp s ≤ Real.exp |κ| := Real.exp_le_exp.mpr hs_le
    calc
      Real.exp s - 1 ≤ s * Real.exp s := hmv
      _ ≤ s * Real.exp |κ| := mul_le_mul_of_nonneg_left hexp_mono hs0
      _ = (|κ| * Real.exp |κ|) * t := by
        dsimp [s]
        rw [abs_of_neg hκ]
        ring

/-- **Annular moments.** For a smooth annular profile `η`, the masked annular moment of the column
at radius `r` differs from `(∫ u ^ (k + 2) η(u) du) z` by at most `C_η r`, uniformly in the
supercell and the ground ensemble, for the smooth mask and for the sharp mask. -/
theorem oneHole_annular_moment_asymptotics :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ) (η : ℝ → ℝ) (r₁ r₂ : ℝ),
        OneHoleAnnularProfile η r₁ r₂ →
        ∃ (r₀ C C_η : ℝ) (L₀ : ℕ),
          0 < r₀ ∧ r₀ ≤ ρ_c ∧ 0 ≤ C ∧ 0 ≤ C_η ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let z := oneHoleMaskedTrace E c Z δ k a
            let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
            let b_sharp := oneHoleMask S n (reducePosition S c) (2 * (δ / (l : ℝ)))
            let I := radialNormalization k η
            ‖z‖ ≤ C ∧
            ‖b_sharp z‖ ≤ C ∧
            ∀ r ∈ Ioc 0 r₀,
              ‖b (oneHoleAnnularMoment E c k η a r) - I • z‖ ≤ C_η * r ∧
              ‖b_sharp (oneHoleAnnularMoment E c k η a r) - I • b_sharp z‖ ≤ C_η * r := by
  intro Λ M c ρ_c Z δ hc hδ k η r₁ r₂ hη
  obtain ⟨t₀, C, C_Q, C_H, L₀, ht₀, ht₀_le, hC, _, _, hmain⟩ := oneHole_harmonic_trace_asymptotics M c ρ_c Z δ hc hδ k
  let r₀ := min t₀ 1
  have hr₀_pos : 0 < r₀ := lt_min ht₀ zero_lt_one
  have hr₀_le_ρ : r₀ ≤ ρ_c := (min_le_left t₀ 1).trans ht₀_le
  let κ := twoHoleKappa Z k
  have hweight_cont : Continuous (fun u : ℝ => u ^ (k + 2) * η u) :=
    (continuous_pow (k + 2)).mul hη.continuous
  have hweight_cs : HasCompactSupport (fun u : ℝ => u ^ (k + 2) * η u) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := r₁) (b := r₂)) fun u hu => ?_
    have h0 : η u = 0 := image_eq_zero_of_notMem_tsupport fun hm => hu (hη.support hm)
    simp [h0]
  have hweight_int : IntegrableOn (fun u : ℝ => u ^ (k + 2) * η u) (Ioi (0 : ℝ)) volume :=
    (hweight_cont.integrable_of_hasCompactSupport hweight_cs).integrableOn
  let M_η : ℝ := ∫ u in Ioi (0 : ℝ), |u ^ (k + 2) * η u|
  have hM_η_nonneg : 0 ≤ M_η := integral_nonneg fun _ => abs_nonneg _
  let K_err : ℝ := C + (|κ| * Real.exp |κ|) * C
  have hK_err_nonneg : 0 ≤ K_err := by positivity
  let C_η : ℝ := M_η * K_err
  refine ⟨r₀, C, C_η, L₀, hr₀_pos, hr₀_le_ρ, hC, mul_nonneg hM_η_nonneg hK_err_nonneg, ?_⟩
  intro l hl hL E a
  obtain ⟨hz_norm, _, _, _, hae_t⟩ := hmain l hl hL E a
  let S := Λ.supercell l hl
  let n := spectators M l
  let z := oneHoleMaskedTrace E c Z δ k a
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  let b_sharp := oneHoleMask S n (reducePosition S c) (2 * (δ / (l : ℝ)))
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hδ_red : 0 < δ / (l : ℝ) := div_pos hδ hl_pos
  have hb_sharp_norm : ‖b_sharp z‖ ≤ C := by
    calc
      ‖b_sharp z‖ ≤ ‖b_sharp‖ * ‖z‖ := b_sharp.le_opNorm z
      _ ≤ 1 * C := mul_le_mul (norm_oneHoleMask_le S n _ _) hz_norm (norm_nonneg z) zero_le_one
      _ = C := one_mul C
  refine ⟨hz_norm, hb_sharp_norm, ?_⟩
  intro r hr
  have hr_pos : 0 < r := hr.1
  have hr_le_t₀ : r ≤ t₀ := hr.2.trans (min_le_left t₀ 1)
  have hr_le_one : r ≤ 1 := hr.2.trans (min_le_right t₀ 1)
  obtain ⟨hfub_int, hfub_eq⟩ := oneHoleAnnularMoment_eq_radialIntegral E c k hη a hr_pos
  -- Commute `b : ColumnSpace S n →L[ℂ] ColumnSpace S n` (as real CLM) inside the radial integral.
  let bR : ColumnSpace S n →L[ℝ] ColumnSpace S n := b.restrictScalars ℝ
  have hb_ann :
      b (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • z =
        ∫ u in Ioi (0 : ℝ),
          (u ^ (k + 2) * η u) •
            ((((r * u) ^ k)⁻¹ • b (oneHoleRadialMoment E c k a (r * u))) - z) := by
    change bR (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • z = _
    rw [hfub_eq, ← bR.integral_comp_comm hfub_int]
    have hI_eq : (radialNormalization k η) • z =
        ∫ u in Ioi (0 : ℝ), (u ^ (k + 2) * η u) • z := by
      unfold radialNormalization
      exact (integral_smul_const (f := fun u : ℝ => u ^ (k + 2) * η u) z).symm
    rw [hI_eq, ← integral_sub (bR.integrable_comp hfub_int) (hweight_int.smul_const z)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [map_smul, smul_sub]
    rfl
  -- Transfer `∀ᵐ t` to `∀ᵐ u` via `u ↦ r * u` (`r > 0`).
  have hqmp : QuasiMeasurePreserving (fun u : ℝ => r * u) volume volume := by
    refine ⟨(measurable_const_mul r).aemeasurable, ?_⟩
    change Measure.map (fun u : ℝ => r • u) volume ≪ volume
    rw [Measure.map_addHaar_smul volume hr_pos.ne']
    exact Measure.absolutelyContinuous_of_le_smul le_rfl
  have hae_u : ∀ᵐ u ∂(volume : Measure ℝ), r * u ∈ Ioc 0 t₀ →
      ‖b (oneHoleRadialMoment E c k a (r * u)) -
          ((r * u) ^ k * Real.exp (-κ * (r * u))) • z‖ ≤
        C * (r * u) ^ ((k : ℝ) + 3 / 2) :=
    (hqmp.ae hae_t).mono fun u hu hmem => (hu hmem).1
  have hbound_smooth :
      ‖b (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • z‖ ≤ C_η * r := by
    rw [hb_ann]
    have hdom_int : IntegrableOn
        (fun u : ℝ => |u ^ (k + 2) * η u| * (K_err * r)) (Ioi (0 : ℝ)) volume :=
      hweight_int.norm.mul_const (K_err * r)
    refine (norm_integral_le_of_norm_le hdom_int ?_).trans_eq ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae_u] with u hu hu_pos
      by_cases hsupp : u ∈ Icc r₁ r₂
      · have hu_le_one : u ≤ 1 := hsupp.2.trans hη.outer_le_one
        have hru_pos : 0 < r * u := mul_pos hr_pos hu_pos
        have hru_le_t₀ : r * u ≤ t₀ :=
          (mul_le_of_le_one_right hr_pos.le hu_le_one).trans hr_le_t₀
        have hru_le_one : r * u ≤ 1 :=
          (mul_le_of_le_one_right hr_pos.le hu_le_one).trans hr_le_one
        have h1 := hu ⟨hru_pos, hru_le_t₀⟩
        let t := r * u
        have ht_pos : 0 < t := hru_pos
        have ht_pow_pos : 0 < t ^ k := pow_pos ht_pos k
        have hsplit : ((t ^ k)⁻¹ • b (oneHoleRadialMoment E c k a t) - z) =
            (t ^ k)⁻¹ • (b (oneHoleRadialMoment E c k a t) -
              (t ^ k * Real.exp (-κ * t)) • z) +
            (Real.exp (-κ * t) - 1) • z := by
          rw [smul_sub, smul_smul, inv_mul_cancel_left₀ ht_pow_pos.ne', sub_smul, one_smul]
          abel
        have hrpow_eq : (t ^ k)⁻¹ * t ^ ((k : ℝ) + 3 / 2) = t * Real.sqrt t := by
          rw [Real.rpow_add ht_pos, Real.rpow_natCast, ← mul_assoc,
            inv_mul_cancel₀ ht_pow_pos.ne', one_mul,
            show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
            Real.rpow_add ht_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr hru_le_one
        have ht_le_r : t ≤ r := mul_le_of_le_one_right hr_pos.le hu_le_one
        have herr1 :
            ‖(t ^ k)⁻¹ • (b (oneHoleRadialMoment E c k a t) -
                (t ^ k * Real.exp (-κ * t)) • z)‖ ≤ C * r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pow_pos)]
          calc
            (t ^ k)⁻¹ * ‖b (oneHoleRadialMoment E c k a t) -
                (t ^ k * Real.exp (-κ * t)) • z‖
              ≤ (t ^ k)⁻¹ * (C * t ^ ((k : ℝ) + 3 / 2)) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pow_pos.le)
            _ = C * (t * Real.sqrt t) := by
                rw [← mul_assoc, mul_comm (t ^ k)⁻¹ C, mul_assoc, hrpow_eq]
            _ ≤ C * (r * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ht_le_r hsqrt_le (Real.sqrt_nonneg t) hr_pos.le) hC
            _ = C * r := by ring
        have herr2 : ‖(Real.exp (-κ * t) - 1) • z‖ ≤ ((|κ| * Real.exp |κ|) * C) * r := by
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |Real.exp (-κ * t) - 1| * ‖z‖
              ≤ ((|κ| * Real.exp |κ|) * t) * C :=
                mul_le_mul (abs_exp_neg_mul_sub_one_le κ ht_pos.le hru_le_one) hz_norm
                  (norm_nonneg z) (by positivity)
            _ ≤ ((|κ| * Real.exp |κ|) * r) * C :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ht_le_r (by positivity)) hC
            _ = ((|κ| * Real.exp |κ|) * C) * r := by ring
        have htot : ‖(t ^ k)⁻¹ • b (oneHoleRadialMoment E c k a t) - z‖ ≤ K_err * r := by
          rw [hsplit]
          refine (norm_add_le _ _).trans ?_
          dsimp [K_err]
          linarith
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left htot (abs_nonneg _)
      · have h0 : η u = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hsupp (hη.support hm)
        simp [h0]
    · dsimp [C_η, M_η]
      rw [integral_mul_const]
      ring
  refine ⟨hbound_smooth, ?_⟩
  -- the sharp mask: `b_sharp ∘ b = b_sharp` and `‖b_sharp‖ ≤ 1`
  let b_sharpR : ColumnSpace S n →L[ℝ] ColumnSpace S n := b_sharp.restrictScalars ℝ
  have hsharp_eq :
      b_sharp (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • b_sharp z =
        b_sharp (b (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • z) := by
    change b_sharpR (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • b_sharpR z =
      b_sharpR (b (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • z)
    rw [map_sub, map_smul]
    congr 1
    exact (oneHoleMask_two_comp_oneHoleSmoothMask S n _ hδ_red _).symm
  rw [hsharp_eq]
  calc
    ‖b_sharp (b (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • z)‖
      ≤ ‖b_sharp‖ * ‖b (oneHoleAnnularMoment E c k η a r) - (radialNormalization k η) • z‖ :=
        b_sharp.le_opNorm _
    _ ≤ 1 * (C_η * r) :=
        mul_le_mul (norm_oneHoleMask_le S n _ _) hbound_smooth (norm_nonneg _) zero_le_one
    _ = C_η * r := one_mul _

end ThermalCrystals.Ground
