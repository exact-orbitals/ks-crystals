import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.TwoTagChartCount

/-! # Scalar Young payment for the fourth field moment

Only the sixteenth and eighth moments of the enlarged count and the
second moment of the field-derivative square sum are required. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary


/-- Any two fixed pure enlarged-count prices are
uniform for the full ground law, at every observation centre. This is a
finite-cover application of the existing physical exponential count moment. -/
theorem oneHole_ground_count_power_payments {Λ : Lattice} (M : NeutralMotif Λ) (R : ℝ)
    (hi lo : ℕ) (hlo : lo ≤ hi) :
    ∃ C ≥ (0 : ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (z : Phys),
      let S := Λ.supercell l hl;
      let m := fun x : SectorConfig (M.q*l^3) => 1 + taggedCount (radialCoreBall S z R) x;
      Integrable (fun x => m x ^ hi) E.configurationLaw ∧
      Integrable (fun x => m x ^ lo) E.configurationLaw ∧
      (∫ x, m x ^ hi ∂E.configurationLaw) + (∫ x, m x ^ lo ∂E.configurationLaw) ≤ C := by
  obtain ⟨r, hr, a, ha, D, hD, hlocal⟩ := groundCountExpMoment_physical M
  obtain ⟨cover, hne, hcover⟩ := exists_radialCoreBall_chart_cover R hr
  let B := (cover.card : ℝ) ^ (hi+1) * twoTagMomentConst a D hi
  have hB : 0 ≤ B := by
    have hden : 0 ≤ 1 - Real.exp (-a / 2) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    dsimp [B, twoTagMomentConst]
    positivity
  refine ⟨2*B, by positivity, ?_⟩
  intro l hl E z S m
  let μ := E.configurationLaw
  let V := radialCoreBall S z R
  have hm (x : SectorConfig (M.q*l^3)) : 1 ≤ m x := by
    change 1 ≤ 1 + taggedCount V x
    linarith [GroundCell.taggedCount_nonneg' V x]
  have hmM : Measurable m :=
    (measurable_taggedCount (measurableSet_radialCoreBall ..)).const_add 1
  have hcap : (∫⁻ x, ENNReal.ofReal (m x ^ hi) ∂μ) ≤ ENNReal.ofReal B := by
    have hlocal' (j) (_ : j ∈ cover) :=
      E.count_pow_lintegral_le hi (by linarith : 0 < a / 2) Subset.rfl (hlocal E (z+j)).2
    have H := E.count_pow_lintegral_le_cover hne (hcover S z)
      (fun j _ => measurableSet_radialCoreBall S (z+j) r) hi hlocal'
    dsimp only [B]
    rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact H
  have hm0 (x : SectorConfig (M.q*l^3)) : 0 ≤ m x := zero_le_one.trans (hm x)
  have h16 : Integrable (fun x => m x ^ hi) μ := by
    refine ⟨(hmM.pow_const hi).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hm0 _) _)]
    exact hcap.trans_lt ENNReal.ofReal_lt_top
  have hmono (x : SectorConfig (M.q*l^3)) : m x ^ lo ≤ m x ^ hi :=
    pow_le_pow_right₀ (hm x) hlo
  have h8 : Integrable (fun x => m x ^ lo) μ := by
    refine h16.mono' (hmM.pow_const lo).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hm0 _) _)]
    exact hmono x
  have hI8 := integral_mono h8 h16 hmono
  rw [← ofReal_integral_eq_lintegral_ofReal h16 (ae_of_all _ fun x => pow_nonneg (hm0 x) _)] at hcap
  have hI16 := (ENNReal.ofReal_le_ofReal_iff hB).mp hcap
  exact ⟨h16, h8, by linarith only [hI8, hI16]⟩

end ThermalCrystals.Ground
