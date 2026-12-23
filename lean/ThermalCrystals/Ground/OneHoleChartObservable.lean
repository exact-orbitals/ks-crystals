module

public import ThermalCrystals.Ground.FrequencyCountBound
public import ThermalCrystals.Ground.OneHoleForm

/-! # Transfer of ground-law observables to a one-hole chart

A chart of arbitrary fixed radius costs a single local occupation count. In
particular, using the full ground law does not introduce a supercell particle
factor. The one-hole mask can only reduce this cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport

/-- A nonnegative permutation-invariant configuration observable on the masked
one-tag chart is bounded by its local-count-weighted ground-law integral.
The geometric constant is uniform over the supercells and all translations. -/
theorem oneHole_chart_observable_le_groundLaw (Λ : Lattice) (R : ℝ) :
    ∃ T ≥ (0 : ℝ), ∀ {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) (c : Phys) (width : ℝ)
      (Φ : SectorConfig (M.q * l ^ 3) → ℝ≥0∞), Measurable Φ →
      (∀ (σ : Equiv.Perm (Fin (M.q * l ^ 3))) X, Φ (X ∘ σ) = Φ X) →
      let S := Λ.supercell l hl
      let n := spectators M l
      let mask := oneHoleSmoothMask S n (reducePosition S c) width
      (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        Φ (tagJoin (particles_succ M hl) ((reducePosition S (c + x), p.2.1), p.2.2)) *
          ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n) ≤
        ENNReal.ofReal T * ∫⁻ X,
          configCountE (torusBall S c R) X * Φ X ∂E.configurationLaw := by
  obtain ⟨T, hT, lift⟩ := setLIntegral_chart_ball_le Λ R
  refine ⟨T, hT, ?_⟩
  intro M l hl E c width Φ hΦ perm S n mask
  let hN := particles_succ M hl
  let V := torusBall S c R
  let g (q : (Cell × Fin 2) × SectorConfig n) :=
    V.indicator 1 q.1.1 * Φ (tagJoin hN q)
  have hV : MeasurableSet V := measurableSet_radialCoreBall _ _ _
  have hg : Measurable g :=
    ((measurable_const.indicator hV).comp (measurable_fst.comp measurable_fst)).mul
      (hΦ.comp (tagJoin hN).measurable)
  let J (v : Cell) :=
    ∫⁻ p, g ((v, p.2.1), p.2.2) * ‖E.columnFun v p‖ₑ ^ 2 ∂columnMeasure S n
  have hJ : Measurable J := by
    have hmap : Measurable (fun q : Cell × ColumnIndex n => ((q.1, q.2.2.1), q.2.2.2)) :=
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hnorm : Measurable (fun q : Cell × ColumnIndex n => ‖E.columnFun q.1 q.2‖ₑ ^ 2) :=
      E.columnFun_stronglyMeasurable.measurable.eNorm.pow_const 2
    have hm : Measurable (fun q : Cell × ColumnIndex n =>
      g ((q.1, q.2.2.1), q.2.2.2) * ‖E.columnFun q.1 q.2‖ₑ ^ 2) :=
      (hg.comp hmap).mul hnorm
    exact hm.lintegral_prod_right'
  have hColumn := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
    (ae_greenProjection_of_ae_cellMeasure S E.ae_column_eq_columnFun)
  calc
    _ ≤ ∫⁻ x in ball (0 : Phys) R, J (greenProjection S (c + x)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hColumn, ae_restrict_mem measurableSet_ball] with x hx hxb
      have hv : reducePosition S (c+x) ∈ V := by
        refine ⟨c+x, ?_, rfl⟩
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (mem_ball_zero_iff.mp hxb).le
      have hu : E.chartColumn c x = E.column (greenProjection S (c+x)) := E.chartColumn_eq c x
      refine lintegral_mono_ae ?_
      filter_upwards [oneHoleSmoothMask_coe S n (reducePosition S c) width (E.chartColumn c x), hx]
        with p hm hp
      rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, hp]
      change _ ≤ V.indicator 1 (reducePosition S (c+x)) *
        Φ (tagJoin hN ((reducePosition S (c+x), p.2.1), p.2.2)) * ‖E.columnFun (greenProjection S (c+x)) p‖ₑ ^ 2
      rw [indicator_of_mem hv, Pi.one_apply, one_mul]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (abs_oneHoleSmoothSymbol_le _ _ _ p)) 2)) _
    _ = ∫⁻ y in ball c R, J (greenProjection S y) := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      conv_rhs => rw [← lintegral_add_left_eq_self _ c]
      refine lintegral_congr fun x => ?_
      have hm : c+x ∈ ball c R ↔ x ∈ ball (0 : Phys) R := by
        rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]
      by_cases hx : x ∈ ball (0 : Phys) R
      · rw [indicator_of_mem hx, indicator_of_mem (hm.mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hm.mp h))]
    _ ≤ ENNReal.ofReal T * ∫⁻ z, J z ∂cellMeasure S := lift l hl c hJ
    _ = _ := by
      dsimp only [J]
      rw [E.lintegral_columnFun_tagJoin hg]
      have hI (X : SectorConfig (M.q * l ^ 3)) :
          g ((tagJoin hN).symm X) = V.indicator 1 (X (tagIndex hN)).1 * Φ X := by
        dsimp only [g]
        rw [(tagJoin hN).apply_symm_apply]
        rw [tagJoin_symm_apply]
      simp_rw [hI]
      exact congrArg (ENNReal.ofReal T * ·) (E.tag_exchange hV hΦ perm (tagIndex hN))

end ThermalCrystals.Ground
