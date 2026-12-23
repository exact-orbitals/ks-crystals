module

public import ThermalCrystals.Ground.PolarIntegrationByParts

/-! # Integrability of angular coefficients on positive radial annuli -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module MvPolynomial
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem integrable_polar_average {F : Phys → H} (hF : StronglyMeasurable F)
    (hi : Integrable F) :
    IntegrableOn (fun r : ℝ => r ^ 2 • ∫ u : sphere (0 : Phys) 1,
      F (r • (u : Phys)) ∂sphMeasure) (Ioi 0) := by
  have hm := (hF.comp_measurable measurable_smul_sphere).integral_prod_right' (ν := sphMeasure)
  refine ⟨((continuous_id.pow 2).stronglyMeasurable.smul hm).aestronglyMeasurable, ?_⟩
  have h := hi.hasFiniteIntegral
  rw [HasFiniteIntegral, lintegral_polar_radial hF.eNorm] at h
  refine lt_of_le_of_lt (lintegral_mono fun r => ?_) h
  rw [eNorm_smul, Real.eNorm_eq_ofReal (sq_nonneg _)]
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

omit [CompleteSpace H] in
private theorem integrableOn_test_polyCoeff_meas {p : Poly3} {d : ℕ} (hp : p.IsHomogeneous d)
    {f : Phys → H} (hf : MemLp f 2 volume) (hm : StronglyMeasurable f)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioi 0) :
    IntegrableOn (fun r : ℝ => θ r • ∫ u : sphere (0 : Phys) 1,
      peval p u • f (r • (u : Phys)) ∂sphMeasure) (Ioi 0) := by
  let η (r : ℝ) := θ r / r ^ (d + 2)
  obtain ⟨hd, hcs, hsub⟩ := div_pow_radial_test hθ hc hs (d+2)
  have hc' := (contDiff_radTest hd hsub hcs p).continuous
  have hi := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hc' (hasCompactSupport_radTest hsub hcs p)
  apply (integrable_polar_average (hc'.stronglyMeasurable.smul hm) hi).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hn : ‖r • (u : Phys)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
  change r ^ 2 • (radTest η p (r • (u : Phys)) • f _) = θ r • (peval p u • f _)
  simp only [radTest, η, hn, peval_smul hp, smul_smul]
  congr 1
  rw [pow_add]
  field_simp [ne_of_gt (show 0 < r from hr)]

omit [CompleteSpace H] in
/-- A localized polynomial moment is integrable for every representative of an L² field. -/
theorem integrableOn_test_polyCoeff {p : Poly3} {d : ℕ} (hp : p.IsHomogeneous d)
    {f : Phys → H} (hf : MemLp f 2 volume)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioi 0) :
    IntegrableOn (fun r : ℝ => θ r • ∫ u : sphere (0 : Phys) 1,
      peval p u • f (r • (u : Phys)) ∂sphMeasure) (Ioi 0) := by
  let F := hf.toLp f
  have hi := integrableOn_test_polyCoeff_meas hp (Lp.memLp F) (Lp.stronglyMeasurable F) hθ hc hs
  apply hi.congr
  filter_upwards [ae_sphere_of_ae hf.coeFn_toLp] with r hr
  congr 1
  apply integral_congr_ae
  filter_upwards [hr] with u hu
  exact congrArg (fun v => peval p u • v) hu

/-- Positive-radius scalar tests detect equality of sphere slices once all their
compact localizations are integrable. -/
theorem ae_zero_of_radial_tests {z : ℝ → H}
    (hi : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioi 0 →
      IntegrableOn (fun r => θ r • z r) (Ioi 0))
    (hz : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioi 0 →
      (∫ r in Ioi (0 : ℝ), θ r • z r) = 0) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), z r = 0 := by
  apply (ae_restrict_iff' measurableSet_Ioi).2
  apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · intro x hx
    have hx' : 0 < x := hx
    let B : ContDiffBump x := ⟨x/4, x/2, by positivity, by linarith⟩
    have hB : closedBall x B.rOut ⊆ Ioi 0 := by
      intro y hy
      rw [mem_closedBall, Real.dist_eq] at hy
      change |y-x| ≤ x/2 at hy
      exact lt_of_lt_of_le (by linarith : 0 < x-x/2) (by linarith [neg_abs_le (y-x)])
    have hsup : tsupport (B : ℝ → ℝ) ⊆ Ioi 0 := B.tsupport_eq.trans_subset hB
    have hh := hi B B.contDiff B.hasCompactSupport hsup
    have hin : ball x B.rIn ⊆ Ioi 0 :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall B.rIn_lt_rOut.le)).trans hB
    refine ⟨ball x B.rIn, nhdsWithin_le_nhds (ball_mem_nhds x B.rIn_pos), ?_⟩
    exact (hh.mono_set hin).congr_fun (fun y hy => by
      change B y • z y = z y
      rw [B.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]) measurableSet_ball
  · intro θ hθ hc hs
    rw [← hz θ hθ hc hs, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun r hr => by rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)), zero_smul])]

end ThermalCrystals.Ground
