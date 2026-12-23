module

public import ThermalCrystals.Ground.ColumnNeutrality
public import ThermalCrystals.Ground.ColumnWithHoleForm

/-!
# A cutoff in a function of the configuration

If a function `F` of the configuration is at most `T` with probability at least one half in the
state `w`, then the normalized state `χ(F / T) w` has a density at most twice that of `w`, and
`F ≤ 2T` holds in it.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.Transport
open Interacting Spectator SmoothMultiplier FieldWeightedJets

set_option maxHeartbeats 600000 in
/-- If the event `F ≤ T` has mass at least one half, the cutoff `χ (F / T)` keeps at least half of
the mass, the law of the normalized cut-off column is at most twice the original law, and it lives
on `F ≤ 2 * T`. -/
theorem exists_normalized_cutoff {S : Lattice} {n : ℕ} (w : ColumnSpace S n)
    (F : (Fin n → Cell × Fin 2) → ℝ) (hF : Measurable F)
    {T : ℝ} (hT : 0 < T) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hbound : ∀ t, |χ t| ≤ 1) (hone : ∀ t, t ≤ 1 → χ t = 1)
    (hoff : ∀ t, 2 ≤ t → χ t = 0)
    (hgood : ENNReal.ofReal (1 / 2) ≤ columnLaw S w {q | F q ≤ T}) :
    ∃ z : ColumnSpace S n,
      (∀ᵐ p ∂columnMeasure S n, z p = χ (F p.2.2 / T) • w p) ∧
      1 / 2 ≤ ‖z‖ ^ 2 ∧ ‖normalizeColumn z‖ = 1 ∧
      columnLaw S (normalizeColumn z) ≤ ENNReal.ofReal 2 • columnLaw S w ∧
      ∀ᵐ q ∂columnLaw S (normalizeColumn z), F q ≤ 2 * T := by
  let πq := fun p : ColumnIndex n => p.2.2
  have hπ : Measurable πq := measurable_snd.comp measurable_snd
  let g := fun p : ColumnIndex n => χ (F (πq p) / T) • w p
  have hg : MemLp g 2 (columnMeasure S n) := by
    refine (Lp.memLp w).of_le
      (((hχ.comp ((hF.comp hπ).div_const T)).smul (Lp.stronglyMeasurable w).measurable).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbound _)
  let z := hg.toLp g
  have hz : ∀ᵐ p ∂columnMeasure S n, z p = χ (F (πq p) / T) • w p := hg.coeFn_toLp
  have hset (u : ColumnSpace S n) (A : Set (Fin n → Cell × Fin 2)) (hA : MeasurableSet A) :
      columnLaw S u A = ∫⁻ p in πq ⁻¹' A, ‖u p‖ₑ ^ 2 ∂columnMeasure S n := by
    rw [columnLaw, Measure.map_apply hπ hA, withDensity_apply _ (hπ hA)]
  have heq : columnLaw S w {q | F q ≤ T} = columnLaw S z {q | F q ≤ T} := by
    have hA := measurableSet_le hF (measurable_const (a := T))
    rw [hset w _ hA, hset z _ hA]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem (hπ hA)] with p hp hmem
    have hle : F (πq p) ≤ T := hmem
    rw [hp, hone _ ((div_le_one hT).mpr hle), one_smul]
  have hm : 1 / 2 ≤ ‖z‖ ^ 2 := by
    have h := (hgood.trans_eq heq).trans (measure_mono (subset_univ _))
    rw [columnLaw_univ] at h
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero] at hm
    norm_num at hm
  have hscale : columnLaw S (normalizeColumn z) =
      ENNReal.ofReal ((‖z‖⁻¹ : ℝ) ^ 2) • columnLaw S z :=
    jetColumnLaw_smul_real (‖z‖⁻¹ : ℝ) z
  refine ⟨z, hz, hm, norm_normalizeColumn hz0, ?_, ?_⟩
  · have hzw : columnLaw S z ≤ columnLaw S w := by
      unfold columnLaw
      refine Measure.map_mono ?_ hπ
      apply withDensity_mono
      filter_upwards [hz] with p hp
      apply pow_le_pow_left₀ (by positivity)
      rw [hp, eNorm_smul, Real.eNorm_eq_ofReal_abs]
      exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr (hbound _))
    have hc : (‖z‖⁻¹ : ℝ) ^ 2 ≤ 2 := by
      rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity : 0 < ‖z‖ ^ 2)]
      linarith
    rw [hscale]
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hc) (hzw A) bot_le bot_le
  · rw [ae_iff, hscale, smul_apply, smul_eq_mul]
    have hA : MeasurableSet {q | ¬ F q ≤ 2 * T} := (measurableSet_le hF measurable_const).compl
    rw [hset z _ hA]
    suffices (∫⁻ p in πq ⁻¹' {q | ¬ F q ≤ 2 * T}, ‖z p‖ₑ ^ 2 ∂columnMeasure S n) = 0 by
      rw [this, mul_zero]
    calc
      _ = ∫⁻ _p in πq ⁻¹' {q | ¬ F q ≤ 2 * T}, (0 : ℝ≥0∞) ∂columnMeasure S n := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem (hπ hA)] with p hp hmem
        have hlt : 2 * T < F (πq p) := lt_of_not_ge hmem
        rw [hp, hoff _ ((le_div_iff₀ hT).mpr hlt.le), zero_smul, eNorm_zero, zero_pow two_ne_zero]
      _ = 0 := lintegral_zero

end ThermalCrystals.Ground.Transport
