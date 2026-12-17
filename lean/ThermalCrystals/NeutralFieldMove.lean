import ThermalCrystals.Defs

/-!
# Local energy budget for moving smeared negative charges

The potential is given in Euclidean chart coordinates. Its gradient represents the old
field on the chart, while the dipole fields in the quadratic increment are given as
`L²` elements of the ambient measure space.
-/

open MeasureTheory Set Filter
open scoped Convolution ENNReal ContDiff Pointwise

noncomputable section

namespace ThermalCrystals

/-- New charge minus old charge for unit negative particles moved from `y` to `z`.
An old negative charge is subtracted and a new negative charge is added at each move. -/
def relocationCharge {n : ℕ} (η : Phys → ℝ) (y z : Fin n → Phys) (x : Phys) : ℝ :=
  ∑ i, (η (x - y i) - η (x - z i))

/-- The quadratic term of field energy in the `4π` Poisson convention. -/
theorem neutral_relocation_quadratic_cost {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (F : Fin n → Lp Phys 2 μ) {D : ℝ} (hF : ∀ i, ‖F i‖ ≤ D) :
    (8 * Real.pi)⁻¹ * ‖∑ i, F i‖ ^ 2 ≤ (n : ℝ) ^ 2 * D ^ 2 / (8 * Real.pi) := by
  have hsum : ‖∑ i, F i‖ ≤ (n : ℝ) * D := by
    calc
      ‖∑ i, F i‖ ≤ ∑ i, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => hF i
      _ = (n : ℝ) * D := by simp
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  rw [mul_pow] at hsq
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem hasFDerivAt_neutral_smear {η φ : Phys → ℝ} (hη : Continuous η)
    (hη_c : HasCompactSupport η) (hφ : ContDiff ℝ 1 φ) (x : Phys) :
    HasFDerivAt (η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ)
      (∫ t, η t • fderiv ℝ φ (x - t)) x := by
  let S := Metric.closedBall x 1 + -tsupport η
  have hS : IsCompact S := (isCompact_closedBall x 1).add hη_c.isCompact.neg
  have hφ' := hφ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hφ'.continuousOn
  change HasFDerivAt (fun y => ∫ t, η t * φ (y - t)) (∫ t, η t • fderiv ℝ φ (x - t)) x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun t => ‖η t‖ * C)
    (Metric.ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun y =>
      (hη.mul (hφ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact (hη.mul (hφ.continuous.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport hη_c.mul_right
  · exact (hη.smul (hφ'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun t y hy => ?_
    rw [norm_smul]
    by_cases ht : t ∈ tsupport η
    · have hmem : y - t ∈ S := by
        rw [sub_eq_add_neg]
        exact add_mem_add (Metric.ball_subset_closedBall hy) (Set.neg_mem_neg.mpr ht)
      exact mul_le_mul_of_nonneg_left (hC _ hmem) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero, zero_mul, zero_mul]
  · exact (hη.integrable_of_hasCompactSupport hη_c).norm.mul_const C
  · refine Eventually.of_forall fun t y _ => ?_
    have h := (hφ.differentiable one_ne_zero (y - t)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const t)
    have hfun : (fun w => η t * φ (w - t)) = η t • (fun w => φ (w - t)) := by
      funext w
      simp only [Pi.smul_apply, smul_eq_mul]
    change HasFDerivAt (fun w => η t * φ (w - t)) _ y
    rw [hfun]
    simpa [Function.comp_def] using h.const_smul (η t)

private theorem norm_fderiv_convolution_le {η φ : Phys → ℝ} {O : Set Phys} {x : Phys}
    (hη : Continuous η) (hη_c : HasCompactSupport η) (hφ : ContDiff ℝ 1 φ)
    (hE : MemLp (gradient φ) 2 (volume.restrict O))
    (hregion : ∀ t ∈ tsupport η, x - t ∈ O) :
    ‖fderiv ℝ (η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x‖ ≤
      Real.sqrt (∫ t, ‖η t‖ ^ 2) * Real.sqrt (∫ t in O, ‖gradient φ t‖ ^ 2) := by
  let ηx : Phys → ℝ := fun t => η (x - t)
  have hηLp : MemLp η 2 volume := hη.memLp_of_hasCompactSupport hη_c
  have hηxLp : MemLp ηx 2 volume := hηLp.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hηx_out (t : Phys) (ht : t ∉ O) : ηx t = 0 := by
    by_contra hne
    have hsupport : x - t ∈ tsupport η := subset_tsupport η hne
    exact ht (by simpa only [sub_sub_cancel] using hregion (x - t) hsupport)
  have hgradNorm (t : Phys) : ‖fderiv ℝ φ t‖ = ‖gradient φ t‖ :=
    ((InnerProductSpace.toDual ℝ Phys).symm.norm_map _).symm
  have hderiv := hasFDerivAt_neutral_smear hη hη_c hφ x
  have hderiv_eq : fderiv ℝ (η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x =
      ∫ t in O, ηx t • fderiv ℝ φ t := by
    rw [hderiv.fderiv]
    change (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ φ) x = _
    rw [convolution_lsmul_swap]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by
        change ηx t • fderiv ℝ φ t = 0
        rw [hηx_out t ht, zero_smul])).symm
  have hηsq : (∫ t in O, ‖ηx t‖ ^ 2) = ∫ t, ‖η t‖ ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by simp [hηx_out t ht])]
    exact integral_sub_left_eq_self (fun t => ‖η t‖ ^ 2) volume x
  have hηxOn : MemLp ηx (ENNReal.ofReal 2) (volume.restrict O) := by
    simpa using hηxLp.mono_measure (Measure.restrict_le_self (s := O))
  have hEOn : MemLp (fun t => ‖gradient φ t‖) (ENNReal.ofReal 2) (volume.restrict O) := by
    simpa using hE.norm
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hηxOn hEOn
  rw [hderiv_eq]
  calc
    ‖∫ t in O, ηx t • fderiv ℝ φ t‖ ≤ ∫ t in O, ‖ηx t • fderiv ℝ φ t‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ t in O, ‖ηx t‖ * ‖gradient φ t‖ := by simp only [norm_smul, hgradNorm]
    _ ≤ Real.sqrt (∫ t, ‖η t‖ ^ 2) * Real.sqrt (∫ t in O, ‖gradient φ t‖ ^ 2) := by
      rw [← hηsq]
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] using hCS

/-- The two relocation bounds. The chart contains the line segments and the field region
contains their translates by the smear support. The cross term uses only the old field
on that region. The dipole norms enter only the quadratic term. -/
theorem neutral_relocation_cost {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {η φ : Phys → ℝ} {V O : Set Phys} (y z : Fin n → Phys)
    (hV : Convex ℝ V) (hV_b : Bornology.IsBounded V) (hy : ∀ i, y i ∈ V) (hz : ∀ i, z i ∈ V)
    (hη : ContDiff ℝ ∞ η) (hη_c : HasCompactSupport η) (hη_even : ∀ x, η (-x) = η x)
    (hη_unit : (∫ x, η x) = 1) (hφ : ContDiff ℝ ∞ φ)
    (hregion : ∀ x ∈ V, ∀ t ∈ tsupport η, x - t ∈ O)
    (hE : MemLp (gradient φ) 2 (volume.restrict O))
    (F : Fin n → Lp Phys 2 μ) {D : ℝ} (hF : ∀ i, ‖F i‖ ≤ D) :
    Integrable (relocationCharge η y z) ∧
      (∫ x, relocationCharge η y z x) = 0 ∧
      Integrable (fun x => φ x * relocationCharge η y z x) ∧
      |∫ x, φ x * relocationCharge η y z x| ≤ (n : ℝ) * Metric.diam V *
        Real.sqrt (∫ x, ‖η x‖ ^ 2) * Real.sqrt (∫ x in O, ‖gradient φ x‖ ^ 2) ∧
      (8 * Real.pi)⁻¹ * ‖∑ i, F i‖ ^ 2 ≤ (n : ℝ) ^ 2 * D ^ 2 / (8 * Real.pi) := by
  let P := η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ
  let A := Real.sqrt (∫ x, ‖η x‖ ^ 2) * Real.sqrt (∫ x in O, ‖gradient φ x‖ ^ 2)
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hP_smooth : ContDiff ℝ 1 P := hη_c.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (hη.of_le (by simp)) hφ.continuous.locallyIntegrable
  have hP_lip (i : Fin n) : |P (y i) - P (z i)| ≤ A * Metric.diam V := by
    let v := y i - z i
    let path (t : ℝ) := z i + t • v
    let rate (t : ℝ) := fderiv ℝ P (path t) v
    have hpath (t : ℝ) : HasDerivAt path v t := by
      simpa only [path, id_eq, one_smul] using (((hasDerivAt_id t).smul_const v).const_add (z i))
    have hrate (t : ℝ) : HasDerivAt (P ∘ path) (rate t) t :=
      ((hP_smooth.differentiable one_ne_zero (path t)).hasFDerivAt.comp_hasDerivAt t (hpath t))
    have hrate_cont : Continuous rate :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((hP_smooth.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hrate t)
      (hrate_cont.intervalIntegrable 0 1)
    have hpathV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ V := by
      have heq : path t = (1 - t) • z i + t • y i := by
        simp only [path, v, smul_sub, sub_smul, one_smul]
        abel
      rw [heq]
      exact hV (hz i) (hy i) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hrate_bound (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖rate t‖ ≤ A * ‖v‖ := by
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using ht)
      exact ((fderiv ℝ P (path t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_convolution_le hη.continuous hη_c hφ₁ hE (hregion _ (hpathV t ht')))
        (norm_nonneg _))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hrate_bound
    rw [hFTC] at h
    have hdiff : |P (y i) - P (z i)| ≤ A * ‖v‖ := by
      simpa [Function.comp_apply, path, v, Real.norm_eq_abs] using h
    exact hdiff.trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem hV_b (hy i) (hz i)) hA)
  have hη_int : Integrable η := hη.continuous.integrable_of_hasCompactSupport hη_c
  have hshift (a : Phys) : Integrable (fun x => η (x - a)) := hη_int.comp_sub_right a
  have hshift_prod (a : Phys) : Integrable (fun x => φ x * η (x - a)) := by
    have hcomp : HasCompactSupport (fun x => η (x - a)) :=
      hη_c.comp_homeomorph (Homeomorph.subRight a)
    exact (hφ.continuous.mul (hη.continuous.comp (continuous_id.sub continuous_const)))
      |>.integrable_of_hasCompactSupport hcomp.mul_left
  have hη_mass (a : Phys) : (∫ x, η (x - a)) = 1 := by
    rw [integral_sub_right_eq_self, hη_unit]
  have hP (a : Phys) : (∫ x, φ x * η (x - a)) = P a := by
    change _ = (η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) a
    rw [convolution_mul_swap]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change φ x * η (x - a) = η (a - x) * φ x
    rw [← neg_sub a x, hη_even, mul_comm]
  have hδ (i : Fin n) : Integrable (fun x => η (x - y i) - η (x - z i)) :=
    (hshift (y i)).sub (hshift (z i))
  have hpair (i : Fin n) : Integrable (fun x => φ x * η (x - y i) - φ x * η (x - z i)) :=
    (hshift_prod (y i)).sub (hshift_prod (z i))
  have hweighted : (fun x => φ x * relocationCharge η y z x) =
      (fun x => ∑ i, (φ x * η (x - y i) - φ x * η (x - z i))) := by
    funext x
    simp only [relocationCharge, Finset.mul_sum, mul_sub]
  refine ⟨integrable_finsetSum _ (fun i _ => hδ i), ?_, ?_, ?_,
    neutral_relocation_quadratic_cost F hF⟩
  · unfold relocationCharge
    rw [integral_finsetSum _ (fun i _ => hδ i)]
    simp_rw [integral_sub (hshift _) (hshift _), hη_mass, sub_self, Finset.sum_const_zero]
  · rw [hweighted]
    exact integrable_finsetSum _ (fun i _ => hpair i)
  · rw [hweighted, integral_finsetSum _ (fun i _ => hpair i)]
    simp_rw [integral_sub (hshift_prod _) (hshift_prod _), hP]
    calc
      |∑ i, (P (y i) - P (z i))| ≤ ∑ i, |P (y i) - P (z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, A * Metric.diam V := Finset.sum_le_sum fun i _ => hP_lip i
      _ = _ := by simp [A]; ring

end ThermalCrystals
