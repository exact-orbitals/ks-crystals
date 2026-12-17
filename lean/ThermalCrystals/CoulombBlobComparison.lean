import ThermalCrystals.Defs
import Common.Analysis.ProbeFree

/-!
# Bare Coulomb estimates for radial replacement

The angular integral is proved explicitly, including the pole-crossing case. The Cartesian
transfer from a radial blob/convolution to this angular integral must be checked separately.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.CoulombBlobComparison

/-- The Coulomb potential of any bounded nonnegative unit density has a uniform finite
bound. The near ball uses the existing exact integral `2π`; the far part uses its unit mass.
No radiality or smoothness is needed for this estimate. -/
theorem bounded_unit_potential {ρ : Phys → ℝ} {M : ℝ}
    (hρ : Integrable ρ (volume : Measure Phys)) (hn : ∀ y, 0 ≤ ρ y)
    (hmass : (∫ y, ρ y) = 1) (hM : 0 ≤ M) (hbd : ∀ y, ρ y ≤ M) (x : Phys) :
    Integrable (fun y => ρ y / dist x y) (volume : Measure Phys) ∧
      (∫ y, ρ y / dist x y) ≤ 2 * Real.pi * M + 1 := by
  let f : Phys → ℝ := fun y => ρ y / dist x y
  have hfn : ∀ y, 0 ≤ f y := fun y => div_nonneg (hn y) dist_nonneg
  have hdist : Continuous (fun y : Phys => dist x y) := continuous_const.dist continuous_id
  have hdmeas : AEStronglyMeasurable (fun y : Phys => dist x y) (volume : Measure Phys) :=
    hdist.aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable f (volume : Measure Phys) := by
    change AEStronglyMeasurable (fun y : Phys => ρ y / dist x y) volume
    exact hρ.aestronglyMeasurable.div₀ hdmeas
  have hnear : (∫⁻ y in Metric.ball x 1, ENNReal.ofReal (f y)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (2 * Real.pi) := by
    calc
      _ ≤ ∫⁻ y in Metric.ball x 1,
          ENNReal.ofReal M * ENNReal.ofReal (dist x y)⁻¹ := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (ρ y / dist x y) ≤
          ENNReal.ofReal M * ENNReal.ofReal ((dist x y)⁻¹)
        rw [← ENNReal.ofReal_mul hM]
        apply ENNReal.ofReal_le_ofReal
        simpa only [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right (hbd y) (inv_nonneg.mpr dist_nonneg)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          CoulombSystems.ProbeFree.lintegral_inv_dist_ball (by norm_num : (0 : ℝ) < 1)]
        norm_num
  have hfar : (∫⁻ y in (Metric.ball x 1)ᶜ, ENNReal.ofReal (f y)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ y in (Metric.ball x 1)ᶜ, ENNReal.ofReal (ρ y) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hd1 : 1 ≤ dist x y := by
          simpa only [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] using hy
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd1)).2
        nlinarith [hn y]
      _ ≤ ∫⁻ y, ENNReal.ofReal (ρ y) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hρ (Eventually.of_forall hn), hmass]
        norm_num
  have htotal : (∫⁻ y, ENNReal.ofReal (f y)) ≤
      ENNReal.ofReal (2 * Real.pi * M + 1) := by
    rw [← lintegral_add_compl _ measurableSet_ball]
    calc
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * Real.pi) + 1 := add_le_add hnear hfar
      _ = _ := by
        rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        congr 1
        ring
  have hfi : Integrable f (volume : Measure Phys) := by
    refine ⟨hfmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hfn _)]
    exact htotal.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfi, ?_⟩
  have ht := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 2 * Real.pi * M + 1) htotal
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hfn),
    ENNReal.toReal_ofReal (integral_nonneg hfn)] at ht
  exact ht

/-- Exact dilation of the bare Coulomb integral in physical dimension three. -/
theorem potential_dilation (ρ : Phys → ℝ) {a : ℝ} (ha : 0 < a) (x : Phys) :
    (∫ y : Phys, (ρ (a⁻¹ • y) / a ^ 3) / dist x y) =
      a⁻¹ * (∫ z : Phys, ρ z / dist (a⁻¹ • x) z) := by
  have hdim : Module.finrank ℝ Phys = 3 := by simp [Phys]
  have hdist (y : Phys) : dist (a⁻¹ • x) (a⁻¹ • y) = a⁻¹ * dist x y := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have heq (y : Phys) : (ρ (a⁻¹ • y) / a ^ 3) / dist x y =
      (a⁻¹ / a ^ 3) * (ρ (a⁻¹ • y) / dist (a⁻¹ • x) (a⁻¹ • y)) := by
    rw [hdist]
    by_cases hxy : dist x y = 0
    · simp [hxy]
    · field_simp [ha.ne', hxy]
  simp_rw [heq]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : Phys => ρ z / dist (a⁻¹ • x) z) ha.le, hdim, smul_eq_mul]
  field_simp [ha.ne']

/-- Integrability is preserved by the same Coulomb dilation. -/
theorem potential_dilation_integrable {ρ : Phys → ℝ} {a : ℝ} (ha : 0 < a) (x : Phys)
    (h : Integrable (fun z : Phys => ρ z / dist (a⁻¹ • x) z) volume) :
    Integrable (fun y : Phys => (ρ (a⁻¹ • y) / a ^ 3) / dist x y) volume := by
  have hc := (h.comp_smul (inv_ne_zero ha.ne')).const_mul (a⁻¹ / a ^ 3)
  refine hc.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  by_cases hxy : dist x y = 0
  · simp [hxy]
  · field_simp [ha.ne', hxy]

/-- Dilation really preserves the unit mass and integrability in physical dimension three. -/
theorem dilated_unit_mass {σ : Phys → ℝ} {a : ℝ} (ha : 0 < a)
    (hi : Integrable σ (volume : Measure Phys)) (hm : (∫ y, σ y) = 1) :
    Integrable (fun y => σ (a⁻¹ • y) / a ^ 3) volume ∧
      (∫ y, σ (a⁻¹ • y) / a ^ 3) = 1 := by
  refine ⟨(hi.comp_smul (inv_ne_zero ha.ne')).div_const _, ?_⟩
  rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume σ ha.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, hm, mul_one]
  exact div_self (pow_ne_zero _ ha.ne')

/-- Uniform potential bound for an actual dilated unit profile, with integrability. -/
theorem dilated_unit_potential {σ : Phys → ℝ} {M a : ℝ}
    (hσ : Integrable σ (volume : Measure Phys)) (hn : ∀ y, 0 ≤ σ y)
    (hmass : (∫ y, σ y) = 1) (hM : 0 ≤ M) (hbd : ∀ y, σ y ≤ M)
    (ha : 0 < a) (x : Phys) :
    Integrable (fun y => (σ (a⁻¹ • y) / a ^ 3) / dist x y) volume ∧
      (∫ y, (σ (a⁻¹ • y) / a ^ 3) / dist x y) ≤ (2 * Real.pi * M + 1) / a := by
  obtain ⟨hi, hb⟩ := bounded_unit_potential hσ hn hmass hM hbd (a⁻¹ • x)
  refine ⟨potential_dilation_integrable ha x hi, ?_⟩
  rw [potential_dilation σ ha x]
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ha.le)

end ThermalCrystals.CoulombBlobComparison
