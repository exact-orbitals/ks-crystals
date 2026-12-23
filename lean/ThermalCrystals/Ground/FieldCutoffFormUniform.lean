module

public import ThermalCrystals.Ground.FieldCutoffPairEnergy
public import ThermalCrystals.Ground.FieldCutoffForm
public import ThermalCrystals.Ground.FieldCutoffGradient
public import ThermalCrystals.Ground.SurvivingTrace

/-! # Uniform bounds for the trial vector

The form, local kinetic and local pair bounds of the normalized trial vector, uniform along the
sequence of surviving traces. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport SmoothMultiplier FieldWeightedJets


/-- **The trial.** The normalized surviving trace `w` is cut off at field energy `K D³` and
normalized again. For `K` large, at least half of `w` lies below the cutoff, the trial has a
hole-form energy bounded independently of `D` and the supercell, and in the ball of radius `2 D` its
kinetic energy and its local field energy, count and pair energy are at most a constant times `D³`.
-/
theorem cutoffTrial_energy_bounds {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hRange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) (hOne : ∀ t ≤ 1, χ t = 1)
    (hOff : ∀ t, 2 ≤ t → χ t = 0) {Bχ : ℝ}
    (hχ' : ∀ t, |deriv χ t| ≤ Bχ) :
    ∃ K H A P : ℝ, 0 < K ∧ 0 ≤ H ∧ 0 ≤ A ∧ 0 ≤ P ∧
      ∀ D : ℝ, 1 ≤ D → ∀ᶠ j in atTop,
        let E := T.G.ensemble j
        let S := Λ.supercell (T.G.size j) (T.G.size_pos j)
        let n := spectators M (T.G.size j)
        let w := normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
        let u := spectatorMul S n (fun p => χ (restoredFieldEnergy E T.η T.a D c p.2.2 / (K * D ^ 3))) w
        let v := normalizeColumn u
        (ENNReal.ofReal (1 / 2 : ℝ) ≤
          ∫⁻ p in {p | restoredFieldEnergy E T.η T.a D c p.2.2 ≤ K * D ^ 3},
            ‖w p‖ₑ ^ 2 ∂columnMeasure S n) ∧
        ‖v‖ = 1 ∧ SpectatorFormDomain E (reducePosition S c) v ∧
        holeForm E (reducePosition S c) v ≤ H ∧
        columnKinetic S (torusBall S c (2 * D)) v ≤ ENNReal.ofReal (A * D ^ 3) ∧
        (∫⁻ q, ENNReal.ofReal (localEnergy S E.cell.green T.η c (2 * D) T.a q) ∂columnLaw S v) ≤
          ENNReal.ofReal (P * D ^ 3) := by
  obtain ⟨K, L₀, hK, hret⟩ := restoredField_half_mass M c T.centre T.hδ T.m
    T.η T.hη T.hs T.sep T.ha_s (by linarith [T.har, T.hr1]) T.hκ
  obtain ⟨C, hC, L₁, hbase⟩ := oneHole_trace_local_bounds M c T.centre T.hδ T.m T.η T.hη
  obtain ⟨Q, hQ, L₂, hgrad⟩ := fieldCutoff_gradient_moment_le M c T.centre T.hδ T.m
    T.η T.hη T.sep T.ha_s χ hχ hχ' hOff
  obtain ⟨B, L₃, hB, hdata⟩ := oneHole_trace_residual M c T.ρc (centreCharge M c) T.δ T.centre T.hδ T.m
  obtain ⟨F₀, hF₀, hlocal⟩ := cutoffTrial_local_pair_energy_le M T.η T.hη T.hs T.sep T.ha_s hK
  let J := Q / K
  let H := 2 * B / T.κ + J / T.κ ^ 2
  let A := 4 / T.κ ^ 2 * (2 * C + J)
  let P := F₀ + 4 * (C / T.κ ^ 2)
  have hJ : 0 ≤ J := div_nonneg hQ hK.le
  have hH : 0 ≤ H := add_nonneg
    (div_nonneg (mul_nonneg (by norm_num) hB) T.hκ.le)
    (div_nonneg hJ (sq_nonneg _))
  have hCκ : 0 ≤ C / T.κ ^ 2 := by positivity
  refine ⟨K, H, A, P, hK, hH, by dsimp [A]; positivity, by dsimp only [P]; positivity, ?_⟩
  intro D hD
  have hD₀ := zero_lt_one.trans_le hD
  have hT : 0 < K * D ^ 3 := mul_pos hK (pow_pos hD₀ _)
  have hDcube : 1 ≤ D ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hD 3
  have haD : T.a ≤ D := by linarith [T.har, T.hr1]
  obtain ⟨L₄, hfit⟩ := chartFits_supercell Λ (2 * D)
  filter_upwards [T.G.size_tendsto.eventually_ge_atTop L₄,
    T.G.size_tendsto.eventually_ge_atTop L₀, T.G.size_tendsto.eventually_ge_atTop L₁,
    T.G.size_tendsto.eventually_ge_atTop L₂, T.G.size_tendsto.eventually_ge_atTop L₃]
    with j hj₄ hj₀ hj₁ hj₂ hj₃
  intro E S n w u v
  let z := oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j)
  have hz : T.κ ≤ ‖z‖ := T.floor j
  obtain ⟨R, hR, hRle⟩ := hdata _ (T.G.size_pos j) hj₃ E (T.i j)
  have hbudget := hbase _ (T.G.size_pos j) hj₁ E (T.i j) D hD₀.le
  have hzlaw : (∫⁻ q, ENNReal.ofReal
      (localCountSq S c (Metric.closedBall 0 (2 * D + T.a)) (5 * T.a) q +
        localPairEnergy S T.η (torusBall S c (2 * D)) q) ∂columnLaw S z) ≤
      ENNReal.ofReal (C * (1 + D ^ 3)) :=
    (le_add_self.trans le_self_add).trans hbudget
  have hw : (∫⁻ q, ENNReal.ofReal
      (localCountSq S c (Metric.closedBall 0 (2 * D + T.a)) (5 * T.a) q +
        localPairEnergy S T.η (torusBall S c (2 * D)) q) ∂columnLaw S w) ≤
      ENNReal.ofReal (C / T.κ ^ 2 * (1 + D ^ 3)) := by
    have hinv : (‖z‖⁻¹ : ℝ) ^ 2 ≤ (T.κ ^ 2)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos T.hκ) (pow_le_pow_left₀ T.hκ.le hz 2)
    have hscale : columnLaw S w = ENNReal.ofReal ((‖z‖⁻¹ : ℝ) ^ 2) • columnLaw S z :=
      jetColumnLaw_smul_real (‖z‖⁻¹ : ℝ) z
    rw [hscale, lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) hzlaw).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (T.κ ^ 2)⁻¹)]
    congr 1
    ring
  let F := restoredFieldEnergy E T.η T.a D c
  have hfit' := hfit _ (T.G.size_pos j) hj₄
  have hm := hret _ (T.G.size_pos j) hj₀ E (T.i j) hz D hD hfit'
  change ENNReal.ofReal (1 / 2 : ℝ) ≤ columnLaw S w {q | F q ≤ K * D ^ 3} at hm
  have hPair := hlocal _ (T.G.size_pos j) E c D hD haD hfit' w
    (C / T.κ ^ 2 * (1 + D ^ 3)) (by positivity) hw χ hχ.continuous.measurable hRange hOne hOff hm
  have hF : Measurable F := restoredFieldEnergy_measurable E T.η T.a D c
  have hSet : MeasurableSet {q | F q ≤ K * D ^ 3} := measurableSet_le hF measurable_const
  have hp : Measurable (fun p : ColumnIndex n => p.2.2) := measurable_snd.comp measurable_snd
  unfold columnLaw at hm
  rw [Measure.map_apply hp hSet, withDensity_apply _ (hp hSet)] at hm
  have hKin : columnKinetic S (torusBall S c (2 * D)) z ≤
      ENNReal.ofReal (C * (1 + D ^ 3)) :=
    (le_self_add.trans le_self_add).trans hbudget
  have hJexact := hgrad _ (T.G.size_pos j) hj₂ E (T.i j) D K hD haD hK
  obtain ⟨hForm, hUpper, hKinetic⟩ := cutoffTrial_form_and_local_kinetic E c T.η T.a D hT
    χ hχ hRange hOne hR T.hκ hz (by positivity : 0 ≤ C * (1 + D ^ 3))
    hJ hB hRle hKin hJexact hm
  have hFcol : Measurable (fun p : ColumnIndex n => F p.2.2) := hF.comp hp
  obtain ⟨_, hUnit, _⟩ := normalized_field_cutoff_trial w (fun p => F p.2.2) hFcol χ
    hχ.continuous.measurable hRange hOne hT hm
  refine ⟨hm, hUnit, hForm, hUpper, hKinetic.trans (ENNReal.ofReal_le_ofReal ?_),
    hPair.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hsmall : C * (1 + D ^ 3) + J ≤ (2 * C + J) * D ^ 3 := by
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hDcube),
        mul_nonneg hJ (sub_nonneg.mpr hDcube)]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 4 / T.κ ^ 2)).trans_eq
      (mul_assoc _ _ _).symm
  · dsimp only [P]
    nlinarith only [mul_nonneg hCκ (sub_nonneg.mpr hDcube)]

end ThermalCrystals.Ground.AveragedRotation
