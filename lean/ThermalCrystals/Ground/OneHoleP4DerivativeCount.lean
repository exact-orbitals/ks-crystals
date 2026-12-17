import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.TwoHoleCountMoments
import ThermalCrystals.Ground.GroundLocalBudgetCover

/-! # The squared fourth-moment derivative price from summable local counts -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private window_jensen weight_mul_summable from ThermalCrystals.Ground.TwoHoleCountMoments

/-- Every fixed positive integer ground-law moment of a nonnegative configuration
observable dominated by a summable bank of translated local counts.
No field moment or independence between window counts is needed. -/
theorem oneHole_derivative_count_power {Λ : Lattice} (M : NeutralMotif Λ) (e : ℕ) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ {ι : Type} [Countable ι] (w : ι → ℝ), (∀ i, 0 ≤ w i) → Summable w →
      ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (z : ι → Phys)
        (D : SectorConfig (M.q*l^3) → ℝ), Measurable D → (∀ q, 0 ≤ D q) →
        (∀ q, D q ≤ ∑' i, w i * (1 + taggedCount
          (radialCoreBall (Λ.supercell l hl) (z i) r) q)) →
        Integrable (fun q => D q ^ (e+1)) E.configurationLaw ∧
          (∫ q, D q ^ (e+1) ∂E.configurationLaw) ≤ (∑' i, w i)^(e+1) * B := by
  classical
  obtain ⟨r, hr, a, ha, K, _, hlocal⟩ := groundCountExpMoment_physical M
  let B := max (twoTagMomentConst a K (e+1)) 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨r, hr, B, hB, ?_⟩
  intro ι hι w hw0 hw l hl E z D hD hD0 hdom
  let S := Λ.supercell l hl
  let μ := E.configurationLaw
  let U (i : ι) := radialCoreBall S (z i) r
  let m (i : ι) (q : SectorConfig (M.q*l^3)) := 1 + taggedCount (U i) q
  let T := ∑' i, w i
  let Y (i : ι) (q : SectorConfig (M.q*l^3)) := w i * (m i q)^(e+1)
  have hT : 0 ≤ T := tsum_nonneg hw0
  have hm (i q) : 0 ≤ m i q := add_nonneg zero_le_one (GroundCell.taggedCount_nonneg' _ _)
  have hmB (i q) : m i q ≤ 1 + ((M.q*l^3 : ℕ) : ℝ) :=
    add_le_add le_rfl (LocalBudget.taggedCount_le_card _ _)
  have hY q : Summable (fun i => Y i q) :=
    weight_mul_summable hw hw0 (fun i => pow_nonneg (hm i q) (e+1))
      (fun i => pow_le_pow_left₀ (hm i q) (hmB i q) (e+1))
  have hY0 (i q) : 0 ≤ Y i q := mul_nonneg (hw0 i) (pow_nonneg (hm i q) _)
  have hpoint (q) : D q ^ (e+1) ≤ T^e * ∑' i, Y i q := by
    refine (pow_le_pow_left₀ (hD0 q) (hdom q) (e+1)).trans
      (window_jensen hw hw0 (fun i => hm i q) (fun i => hmB i q) e)
  have hmmeas (i) : Measurable (m i) :=
    (measurable_taggedCount (measurableSet_radialCoreBall S (z i) r)).const_add 1
  have hmp (i) : (∫⁻ q, ENNReal.ofReal ((m i q)^(e+1)) ∂μ) ≤ ENNReal.ofReal B := by
    have H := E.count_pow_lintegral_le (e+1) (by linarith : 0 < a / 2)
      Subset.rfl (hlocal E (z i)).2
    exact H.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hI : (∫⁻ q, ENNReal.ofReal (D q ^ (e+1)) ∂μ) ≤ ENNReal.ofReal (T^(e+1) * B) := by
    calc
      _ ≤ ∫⁻ q, ENNReal.ofReal (T^e) * ∑' i, ENNReal.ofReal (Y i q) ∂μ := by
        refine lintegral_mono fun q => ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hY0 i q) (hY q),
          ← ENNReal.ofReal_mul (pow_nonneg hT _)]
        exact ENNReal.ofReal_le_ofReal (hpoint q)
      _ = ENNReal.ofReal (T^e) * ∑' i, ENNReal.ofReal (w i) *
          ∫⁻ q, ENNReal.ofReal ((m i q)^(e+1)) ∂μ := by
        have hmeas (i) : AEMeasurable (fun q => ENNReal.ofReal (Y i q)) μ :=
          (show Measurable (Y i) from measurable_const.mul ((hmmeas i).pow_const (e+1))).ennreal_ofReal.aemeasurable
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hmeas]
        congr 1
        refine tsum_congr fun i => ?_
        simp only [Y, ENNReal.ofReal_mul (hw0 i)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (T^(e+1) * B) := by
        calc
          _ ≤ ENNReal.ofReal (T^e) * ∑' i, ENNReal.ofReal (w i) * ENNReal.ofReal B :=
            mul_le_mul_right (tsum_le_tsum fun i => mul_le_mul_right (hmp i) _) _
          _ = _ := by
            rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw0 hw, pow_succ T e,
              ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hT _) hT),
              ENNReal.ofReal_mul (pow_nonneg hT _), mul_assoc]
  have hDint : Integrable (fun q => D q ^ (e+1)) μ := by
    refine ⟨(hD.pow_const (e+1)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hn (q) : ‖D q ^ (e+1)‖ = D q ^ (e+1) := Real.norm_of_nonneg (pow_nonneg (hD0 q) _)
    simpa only [hn] using hI.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hDint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ fun q => pow_nonneg (hD0 q) _)] at hI
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hT _) hB)).mp hI

end ThermalCrystals.Ground
