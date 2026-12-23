module

public import ThermalCrystals.Ground.LiftMollifiedRows

/-! # Fubini for smooth kernels acting on two L² rows -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "μ" => (volume : Measure (Euclid n))

omit [CompleteSpace H] in
theorem kernel_pair_integrable {K : Euclid n → ℝ} (hc : Continuous K) (hk : HasCompactSupport K)
    (u v : Column n H) : Integrable
      (fun z : Euclid n × Euclid n => K (z.1-z.2)*inner ℝ (u z.2) (v z.1)) (Measure.prod μ μ) := by
  have mk : Integrable (fun z => ‖K z‖) μ := hc.norm.integrable_of_hasCompactSupport hk.norm
  have mu : Integrable (fun x => ‖u x‖^2) μ := (Lp.memLp u).integrable_norm_pow (by norm_num)
  have mv : Integrable (fun x => ‖v x‖^2) μ := (Lp.memLp v).integrable_norm_pow (by norm_num)
  have left : Integrable (fun z : Euclid n × Euclid n => ‖K (z.1-z.2)‖*‖u z.2‖^2) (Measure.prod μ μ) :=
    (measurePreserving_sub_prod μ μ).integrable_comp_of_integrable (mk.mul_prod mu)
  have right : Integrable (fun z : Euclid n × Euclid n => ‖v z.1‖^2 * ‖K (z.1-z.2)‖) (Measure.prod μ μ) := by
    have h := (measurePreserving_prod_sub μ μ).integrable_comp_of_integrable (mv.mul_prod mk.comp_neg)
    simpa only [Function.comp_def,neg_sub] using h
  have sm : StronglyMeasurable (fun z : Euclid n × Euclid n => K (z.1-z.2)*inner ℝ (u z.2) (v z.1)) :=
    (hc.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
      (((Lp.stronglyMeasurable u).comp_measurable measurable_snd).inner
      ((Lp.stronglyMeasurable v).comp_measurable measurable_fst))
  refine (left.add right).mono' sm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  change ‖K (z.1-z.2)*inner ℝ (u z.2) (v z.1)‖≤
    ‖K (z.1-z.2)‖*‖u z.2‖^2+‖v z.1‖^2*‖K (z.1-z.2)‖
  rw [norm_mul,mul_comm ‖K (z.1-z.2)‖ (‖u z.2‖^2),←add_mul,mul_comm]
  have ab : ‖u z.2‖*‖v z.1‖≤‖u z.2‖^2+‖v z.1‖^2 := by nlinarith [sq_nonneg (‖u z.2‖-‖v z.1‖), sq_nonneg ‖v z.1‖, sq_nonneg ‖u z.2‖]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ab) (norm_nonneg _)

omit [CompleteSpace H] in
theorem kernel_integrable {K : Euclid n → ℝ} (hc : Continuous K) (hk : HasCompactSupport K)
    (u : Column n H) (y : Euclid n) : Integrable (fun x => K (y-x) • u x) μ :=
  hk.convolutionExists_right (lsmul ℝ ℝ).flip ((Lp.memLp u).locallyIntegrable (by norm_num)) hc y

/-- A compact kernel can be moved between rows with reflection. Both
sides use the given L² representatives and all exchanges are absolutely integrable. -/
theorem kernel_pair_swap {K : Euclid n → ℝ} (hc : Continuous K) (hk : HasCompactSupport K)
    (u v : Column n H) :
    (∫ y, inner ℝ (∫ x, K (y-x) • u x) (v y)) =
      ∫ x, inner ℝ (u x) (∫ y, K (y-x) • v y) := by
  calc
    _ = ∫ y, ∫ x, K (y-x)*inner ℝ (u x) (v y) := by
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      rw [real_inner_comm,←integral_inner (kernel_integrable hc hk u y)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [real_inner_smul_right,real_inner_comm (v y) (u x)])
    _ = ∫ x, ∫ y, K (y-x)*inner ℝ (u x) (v y) :=
      integral_integral_swap (kernel_pair_integrable hc hk u v)
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      have h : Integrable (fun y => K (y-x) • v y) μ := by
        simpa only [Function.comp_apply,neg_sub] using kernel_integrable (hc.comp continuous_neg) (hk.comp_homeomorph (Homeomorph.neg _)) v x
      rw [← integral_inner h]
      simp only [real_inner_smul_right]

end ThermalCrystals.Ground.LiftRegularity
