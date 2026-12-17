import ThermalCrystals.Ground.HardyOneDim
import ThermalCrystals.Ground.PartialWaveRadialGradientBase
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Weighted Cartesian Hardy estimates on smooth Hilbert-valued functions -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Lebesgue measure in an arbitrary positive dimension, in direction-first polar order. -/
private theorem lintegral_polar_succ (m : ℕ) {G : Space (m+1) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ θ : sphere (0 : Space (m+1)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * G (r • (θ : Space (m+1))))
        ∂(volume : Measure (Space (m+1))).toSphere := by
  let E := Space (m+1)
  let μ : Measure E := volume
  have hc : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  let F : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => G ((p.2 : ℝ) • (p.1 : E))
  have hm : Measurable F := hG.comp ((measurable_subtype_coe.comp measurable_snd).smul
    (measurable_subtype_coe.comp measurable_fst))
  have he := μ.measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E - 1 = m := by simp [E, Space]
  rw [hdim] at he
  calc ∫⁻ x, G x = ∫⁻ x : ({0}ᶜ : Set E), G x ∂(μ.comap (↑)) := by
          rw [lintegral_subtype_comap hc G, restrict_compl_singleton]
    _ = ∫⁻ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow m) := by
          rw [← he.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F]
          refine lintegral_congr fun x => ?_
          have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
          simp [F, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
            smul_smul, hn]
    _ = _ := by
          rw [lintegral_prod _ hm.aemeasurable]
          refine lintegral_congr fun θ => ?_
          rw [Measure.volumeIoiPow]
          exact (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
            (hm.comp measurable_prodMk_left)).trans
            (lintegral_subtype_comap measurableSet_Ioi
              (fun r : ℝ => ENNReal.ofReal (r ^ m) * G (r • (θ : E))))

/-- Polar form of the weighted energy. The weight is used only away from zero. -/
private theorem hardy_weight_polar (m : ℕ) (a : ℝ) {F : Space (m+1) → ℝ}
    (hm : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (F x * ‖x‖ ^ a) = ∫⁻ θ : sphere (0 : Space (m+1)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (F (r • (θ : Space (m+1))) * r ^ ((m:ℝ)+a)))
        ∂(volume : Measure (Space (m+1))).toSphere := by
  rw [lintegral_polar_succ m (G := fun x => ENNReal.ofReal (F x * ‖x‖ ^ a)) (ENNReal.measurable_ofReal.comp (hm.mul (measurable_norm.pow_const a)))]
  refine lintegral_congr fun θ => lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hw : ‖(θ : Space (m+1))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw, mul_one,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _), Real.rpow_add hr, Real.rpow_natCast]
  congr 1
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy–Schwarz for the directional derivative in the Euclidean orthonormal basis. -/
private theorem cartesian_dir_sq_le {n : ℕ} (A : Space n →L[ℝ] H) (u : Space n) (hu : ‖u‖ = 1) :
    ‖A u‖ ^ 2 ≤ ∑ i, ‖A (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
  have hex : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
  have ht : ‖A u‖ ≤ ∑ i, |u i| * ‖A (EuclideanSpace.single i (1 : ℝ))‖ := by
    have hsum : (∑ i, u i • A (EuclideanSpace.single i (1 : ℝ))) = A u := by
      simpa only [← map_smul, ← map_sum] using congrArg A hex.symm
    simpa only [hsum, norm_smul, Real.norm_eq_abs] using
      (norm_sum_le (Finset.univ : Finset (Fin n))
        (fun i => u i • A (EuclideanSpace.single i (1 : ℝ))))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => |u i|) (fun i => ‖A (EuclideanSpace.single i (1 : ℝ))‖)
  simp only [sq_abs, ← EuclideanSpace.real_norm_sq_eq, hu, one_pow, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hcs


/-- The weighted Hardy step on the smooth compact core in dimension m+1.
The Cartesian derivative square sum has no dimension-dependent normalization. -/
theorem hilbert_hardy_smooth_step (m : ℕ) (s : ℝ) (hs : 1 < (m : ℝ) - 2*s)
    {f : EuclideanSpace ℝ (Fin (m+1)) → H} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 * ‖x‖ ^ (-(2*s+2))) ≤
      ENNReal.ofReal ((2 / ((m : ℝ)-2*s-1))^2) *
        ∫⁻ x, ENNReal.ofReal ((∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i (1:ℝ))‖^2) *
          ‖x‖ ^ (-(2*s))) := by
  let E := Space (m+1)
  let D : E → ℝ := fun x => ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i (1:ℝ))‖^2
  have hD : Continuous D := continuous_finsetSum _ fun i _ =>
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2
  change _ ≤ _ * ∫⁻ x, ENNReal.ofReal (D x * _)
  rw [hardy_weight_polar m (-(2*s+2)) (F := fun x => ‖f x‖ ^ 2) (hf.continuous.norm.pow 2).measurable,
      hardy_weight_polar m (-(2*s)) hD.measurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  let u : E := θ
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : E)
  let g : ℝ → H := fun r => f (r • u)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.smul contDiff_const)
  have hz : ∀ r, max R 1 ≤ r → g r = 0 := by
    intro r hr
    change f (r • u) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hy := hR h
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hu, mul_one] at hy
    linarith [le_max_left R 1, le_abs_self r]
  have h := hardy_one_dim_weighted hs (lt_max_of_lt_right zero_lt_one) hg hz
  rw [show (m:ℝ) + -(2*s+2) = (m-2*s)-2 by ring,
    show (m:ℝ) + -(2*s) = (m-2*s) by ring]
  refine h.trans (mul_le_mul_right (lintegral_mono_ae ?_) _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hder : deriv g r = fderiv ℝ f (r • u) u := by
    simpa [g, Function.comp_def] using (((hf.differentiable (by norm_num) (r • u)).hasFDerivAt).comp_hasDerivAt r
      ((hasDerivAt_id r).smul_const u)).deriv
  rw [hder]
  -- Real powers are nonnegative on the positive half-line.
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (cartesian_dir_sq_le (fderiv ℝ f (r • u)) u hu) (Real.rpow_nonneg hr.le _))


/-- The unweighted half-line Hardy inequality from zero, with no endpoint at infinity. -/
private theorem hardy_from_zero {g : ℝ → H} (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (‖g r‖^2 / r^2)) ≤
      4 * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (‖deriv g r‖^2) := by
  have hR : (Ioi (0:ℝ)) = ⋃ j : ℕ, Ioo 0 ((j:ℝ)+1) := by
    ext r
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · intro hr
      obtain ⟨j,hj⟩ := exists_nat_gt r
      exact ⟨j,hr,by linarith⟩
    · rintro ⟨j,hj,-⟩
      exact hj
  have hdir : Directed (· ⊆ ·) (fun j : ℕ => Ioo (0:ℝ) ((j:ℝ)+1)) :=
    Monotone.directed_le fun i j hij => Ioo_subset_Ioo_right (by exact_mod_cast Nat.succ_le_succ hij)
  conv_lhs => rw [hR, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun j => ?_
  have hd := (hg.continuous_deriv (by norm_num)).norm.pow 2
  have hi : IntegrableOn (fun r => ‖deriv g r‖^2) (Ioo 0 ((j:ℝ)+1)) :=
    (hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine (hardy_one_dim (by positivity : (0:ℝ)<j+1) hg.continuous.continuousOn h0
    (fun r _ => (hg.differentiable (by norm_num) r).hasDerivAt) hi).trans ?_
  exact mul_le_mul_right (lintegral_mono_set Ioo_subset_Ioi_self) _

/-- Above the ordinary Hardy threshold one can take one further step on a smooth component
vanishing at the origin. The radial exponents on the ray are exactly -2 and zero. -/
theorem hilbert_hardy_vanishing_step (m : ℕ)
    {f : EuclideanSpace ℝ (Fin (m+1)) → H} (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 * ‖x‖ ^ (-((m:ℝ)+2))) ≤
      4 * ∫⁻ x, ENNReal.ofReal ((∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i (1:ℝ))‖^2) *
          ‖x‖ ^ (-(m:ℝ))) := by
  let E := Space (m+1)
  let D : E → ℝ := fun x => ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i (1:ℝ))‖^2
  have hD : Continuous D := continuous_finsetSum _ fun i _ =>
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2
  change _ ≤ 4 * ∫⁻ x, ENNReal.ofReal (D x * _)
  rw [hardy_weight_polar m (-((m:ℝ)+2)) (F := fun x => ‖f x‖^2) (hf.continuous.norm.pow 2).measurable,
      hardy_weight_polar m (-(m:ℝ)) hD.measurable, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun θ => ?_
  let u : E := θ
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  let g : ℝ → H := fun r => f (r • u)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.smul contDiff_const)
  have h := hardy_from_zero hg (by simpa [g] using h0)
  simp only [show (m:ℝ) + -((m:ℝ)+2) = -(2:ℝ) by ring, add_neg_cancel,
    Real.rpow_zero, mul_one]
  refine le_trans ?_ (h.trans (mul_le_mul_right (lintegral_mono fun r => ?_) _))
  · refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    simp [g, Real.rpow_neg hr.le, div_eq_mul_inv, u]
  · have hder : deriv g r = fderiv ℝ f (r • u) u := by
      simpa [g, Function.comp_def] using
        (((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r
          ((hasDerivAt_id r).smul_const u)).deriv
    rw [hder]
    exact ENNReal.ofReal_le_ofReal (cartesian_dir_sq_le _ _ hu)

end ThermalCrystals.Ground
