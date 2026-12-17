import ThermalCrystals.NewtonPoissonTransfer

/-! The physical three-dimensional Coulomb fundamental solution. -/
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Laplacian ENNReal InnerProductSpace Pointwise
namespace ThermalCrystals

private theorem newton_polar {G : Phys → ℝ} (hG : Integrable G) :
    (∫ z, G z) = ∫ θ : sphere (0 : Phys) 1,
      (∫ r : Ioi (0 : ℝ), G ((r : ℝ) • (θ : Phys)) ∂Measure.volumeIoiPow 2)
      ∂(volume : Measure Phys).toSphere := by
  let σ := (volume : Measure Phys).toSphere
  let ν := Measure.volumeIoiPow 2
  let F (p : sphere (0 : Phys) 1 × Ioi (0 : ℝ)) := G ((p.2 : ℝ) • (p.1 : Phys))
  have hpunct : MeasurableSet ({0}ᶜ : Set Phys) := (measurableSet_singleton 0).compl
  let e := homeomorphUnitSphereProd Phys
  have he : MeasurePreserving e ((volume : Measure Phys).comap (↑)) (σ.prod ν) := by
    simpa [e, σ, ν] using (volume : Measure Phys).measurePreserving_homeomorphUnitSphereProd
  have hcomp (z : ({0}ᶜ : Set Phys)) : F (e z) = G (z : Phys) := by
    have hz : (z : Phys) ≠ 0 := z.2
    have hn : ‖(z : Phys)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp only [F, e, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hGsub : Integrable (fun z : ({0}ᶜ : Set Phys) => G z)
      ((volume : Measure Phys).comap (↑)) := by
    exact ((measurePreserving_subtype_coe hpunct).integrable_comp_emb
      (MeasurableEmbedding.subtype_coe hpunct)).mpr hG.integrableOn
  have hF : Integrable F (σ.prod ν) := (he.integrable_comp_emb (Homeomorph.measurableEmbedding e)).mp
    (hGsub.congr (Eventually.of_forall fun z => (hcomp z).symm))
  calc
    _ = ∫ z : ({0}ᶜ : Set Phys), G z ∂((volume : Measure Phys).comap (↑)) := by
      rw [integral_subtype_comap hpunct, restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set Phys), F (e z) ∂((volume : Measure Phys).comap (↑)) := by
      simp only [hcomp]
    _ = ∫ p, F p ∂(σ.prod ν) := he.integral_comp (Homeomorph.measurableEmbedding e) F
    _ = _ := integral_prod F hF

private theorem sphere_mass :
    (volume : Measure Phys).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ]
  norm_num [Phys, Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- The weighted ray derivative has the signed trace at the inner surface,
including its value at radius zero. -/
theorem newton_ray_trace {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (θ : sphere (0:Phys) 1) (a : ℝ) :
    (∫ r in Ioi a, fderiv ℝ φ (r • (θ : Phys)) θ) = -φ (a • (θ : Phys)) := by
  let f := fun r : ℝ => φ (r • (θ : Phys))
  have hθ : (θ : Phys) ≠ 0 := ne_of_mem_sphere θ.property one_ne_zero
  have hcf : HasCompactSupport f := hc.comp_isClosedEmbedding (isClosedEmbedding_smul_left hθ)
  have hf : ContDiff ℝ ∞ f := hs.comp (contDiff_id.smul contDiff_const)
  have hd (r : ℝ) : deriv f r = fderiv ℝ φ (r • (θ : Phys)) θ := by
    have hline : HasDerivAt (fun t : ℝ => t • (θ : Phys)) (θ : Phys) r := by
      simpa using (hasDerivAt_id r).smul_const (θ : Phys)
    exact (((hs.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r hline).deriv
  simpa only [hd] using hcf.integral_Ioi_deriv_eq (hf.of_le (by simp)) a

private theorem inv_sq_integrable : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹^2) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ (measurable_norm.inv.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun x => by simp [inv_pow]

private theorem radial_majorant {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : Phys => ‖fderiv ℝ φ x‖ * ‖x‖⁻¹^2) volume :=
  inv_sq_integrable.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ)
    (hs.continuous_fderiv (by simp)).norm (hc.fderiv ℝ).norm

private theorem radial_bound (L : Phys →L[ℝ] ℝ) (x : Phys) {d : ℝ}
    (hd : ‖x‖ ≤ d) (hx : x ≠ 0) :
    ‖L x / d^3‖ ≤ ‖L‖ * ‖x‖⁻¹^2 := by
  have hp := norm_pos_iff.mpr hx
  have hdpos := hp.trans_le hd
  rw [norm_div, Real.norm_of_nonneg (pow_nonneg hdpos.le 3)]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hp 3)
    (pow_le_pow_left₀ hp.le hd 3)).trans
  apply (div_le_div_of_nonneg_right (L.le_opNorm x) (pow_nonneg hp.le 3)).trans_eq
  field_simp

/-- Integrated Coulomb flux of a general compact smooth test. -/
theorem newton_radial_flux {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x x / ‖x‖^3) = -(4 * Real.pi * φ 0) := by
  let G := fun x : Phys => fderiv ℝ φ x x / ‖x‖^3
  have hcont := hs.continuous_fderiv (by simp)
  have hm : Measurable G := (hcont.clm_apply continuous_id).measurable.div (measurable_norm.pow_const 3)
  have hi : Integrable G := (radial_majorant hs hc).mono' hm.aestronglyMeasurable (by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Phys)) (0:Phys))] with x hx
    exact radial_bound _ x le_rfl hx)
  change (∫ x, G x) = _
  rw [newton_polar hi]
  have ray (θ : sphere (0:Phys) 1) :
      (∫ r : Ioi (0:ℝ), G ((r:ℝ) • (θ:Phys)) ∂Measure.volumeIoiPow 2) = -φ 0 := by
    have normθ : ‖(θ:Phys)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    rw [Measure.volumeIoiPow]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (by fun_prop),
      integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (r^2).toNNReal • G (r • (θ:Phys)))]
    calc
      _ = ∫ r in Ioi (0:ℝ), fderiv ℝ φ (r • (θ:Phys)) θ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hp : 0 < r := hr
        simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul,
          G, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hp, normθ, mul_one]
        field_simp
      _ = _ := by simpa using newton_ray_trace hs hc θ 0
  simp_rw [ray]
  rw [integral_const, sphere_mass, smul_eq_mul, mul_neg]


private def radius (e : ℝ) (x : Phys) := Real.sqrt (‖x‖^2+e)
private def softened (e : ℝ) (x : Phys) := (radius e x)⁻¹

private theorem radius_pos {e : ℝ} (he : 0 < e) (x : Phys) : 0 < radius e x :=
  Real.sqrt_pos.mpr (by positivity)

private theorem norm_le_radius {e : ℝ} (he : 0 ≤ e) (x : Phys) : ‖x‖ ≤ radius e x :=
  (Real.sqrt_sq (norm_nonneg x)) ▸ Real.sqrt_le_sqrt (show ‖x‖^2 ≤ ‖x‖^2+e by linarith)

private theorem softened_contDiff {e : ℝ} (he : 0 < e) : ContDiff ℝ ∞ (softened e) := by
  have h : ContDiff ℝ ∞ (radius e) := ((contDiff_norm_sq ℝ).add contDiff_const).sqrt
    (fun x => ne_of_gt (by positivity))
  exact h.inv (fun x => (radius_pos he x).ne')

private theorem softened_deriv {e : ℝ} (he : 0 < e) (x v : Phys) :
    fderiv ℝ (softened e) x v = -inner ℝ x v / (radius e x)^3 := by
  have hs : HasFDerivAt (fun y : Phys => ‖y‖^2+e) ((2:ℕ) • innerSL ℝ x) x := by
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const e
  have hp : 0 < ‖x‖^2+e := by positivity
  have h := (hasDerivAt_inv (radius_pos he x).ne').comp_hasFDerivAt x
    ((Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt x hs)
  change fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ radius e) x v = _
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul,
    nsmul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat]
  change _ = -inner ℝ x v / (Real.sqrt (‖x‖^2+e))^3
  unfold radius
  field_simp [(Real.sqrt_pos.mpr hp).ne']

private theorem compact_right {u v : Phys → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hc : HasCompactSupport v) : Integrable (fun x => u x*v x) :=
  (hu.mul hv).integrable_of_hasCompactSupport hc.mul_left

private theorem test_lap_data {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (Δ φ) ∧ HasCompactSupport (Δ φ) := by
  constructor
  · simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    apply continuous_finsetSum
    intro i _
    have h : Continuous (iteratedFDeriv ℝ 2 φ) := hs.continuous_iteratedFDeriv (by simp)
    fun_prop
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hy
    have hz : φ =ᶠ[𝓝 x] 0 := Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds hy)
      fun y h => image_eq_zero_of_notMem_tsupport h
    apply hx
    simpa only [Pi.zero_def, InnerProductSpace.laplacian_const] using
      (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds

private theorem softened_ibp {e : ℝ} (he : 0 < e) {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : (∫ x, softened e x * (Δ φ) x) =
      ∫ x, fderiv ℝ φ x x / (radius e x)^3 := by
  classical
  let b := stdOrthonormalBasis ℝ Phys
  let d (i : Fin (Module.finrank ℝ Phys)) (x : Phys) := fderiv ℝ φ x (b i)
  have hd i : ContDiff ℝ ∞ (d i) := (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdc i : HasCompactSupport (d i) := hc.fderiv_apply ℝ (b i)
  have deriv_cont {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (v : Phys) :
      Continuous (fun x => fderiv ℝ f x v) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have lap (x : Phys) : (Δ φ) x = ∑ i, fderiv ℝ (d i) x (b i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
    apply Finset.sum_congr rfl
    intro i _
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [d]
    rw [fderiv_clm_apply ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      (differentiableAt_const _)]
    simp
  have hK := softened_contDiff he
  have hi i := compact_right hK.continuous (deriv_cont (hd i) (b i)) ((hdc i).fderiv_apply ℝ (b i))
  have hj i := compact_right (deriv_cont hK (b i)) (hd i).continuous (hdc i)
  have ibp i := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hj i) (hi i)
    (compact_right hK.continuous (hd i).continuous (hdc i))
    (fun x _ => hK.differentiable (by simp) x) (fun x _ => (hd i).differentiable (by simp) x)
  simp_rw [lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [ibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hj i, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have repr : ∑ i, inner ℝ x (b i) * d i x = fderiv ℝ φ x x := by
    simpa only [map_sum, map_smul, smul_eq_mul, real_inner_comm (b _) x, d] using
      congrArg (fderiv ℝ φ x) (b.sum_repr' x)
  simp only [softened_deriv he, neg_div, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [← repr, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- The physical Newton point-source identity. The regularized potential
converges against the Laplacian of the test and its derivative converges
against the physical gradient. The latter integral is the radial trace. -/
theorem newton_point_law : NewtonPointLaw := by
  intro φ hs hc
  let P := Δ φ
  obtain ⟨hP,hPc⟩ := test_lap_data hs hc
  have hR (x : Phys) : Tendsto (fun e : ℝ => radius e x) (𝓝[>] 0) (𝓝 ‖x‖) := by
    have h : Continuous (fun e : ℝ => radius e x) := by unfold radius; fun_prop
    simpa [radius] using (h.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have null : ∀ᵐ x : Phys, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0:Phys))
  have hloc : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
    exact ae_of_all _ fun x => by simp [Real.rpow_neg_one]
  have hleft : Tendsto (fun e => ∫ x, softened e x * P x) (𝓝[>] 0)
      (𝓝 (∫ x, ‖x‖⁻¹ * P x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖P x‖ * ‖x‖⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact ((softened_contDiff he).continuous.mul hP).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [null] with x hx
      rw [norm_mul, show ‖softened e x‖ = (radius e x)⁻¹ from Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos he x).le), mul_comm]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (norm_pos_iff.mpr hx) (norm_le_radius he.le x)) (norm_nonneg _)
    · exact hloc.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) hP.norm hPc.norm
    · filter_upwards [null] with x hx
      exact ((hR x).inv₀ (norm_ne_zero_iff.mpr hx)).mul_const _
  have hright : Tendsto (fun e => ∫ x, fderiv ℝ φ x x / (radius e x)^3) (𝓝[>] 0)
      (𝓝 (∫ x, fderiv ℝ φ x x / ‖x‖^3)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖fderiv ℝ φ x‖ * ‖x‖⁻¹^2)
    · filter_upwards [self_mem_nhdsWithin] with e he
      have hd : Continuous (fun x => radius e x) := by unfold radius; fun_prop
      exact (((hs.continuous_fderiv (by simp)).clm_apply continuous_id).measurable.div (hd.measurable.pow_const 3)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact null.mono fun x hx => radial_bound _ x (norm_le_radius he.le x) hx
    · exact radial_majorant hs hc
    · filter_upwards [null] with x hx
      exact tendsto_const_nhds.div ((hR x).pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  have heq : (fun e => ∫ x, softened e x * P x) =ᶠ[𝓝[>] 0]
      (fun e => ∫ x, fderiv ℝ φ x x / (radius e x)^3) :=
    Filter.Eventually.mono (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0) fun e he => softened_ibp he hs hc
  have ht := tendsto_nhds_unique (hleft.congr' heq) hright
  change (∫ x : Phys, ‖x‖⁻¹ * -P x) = _
  simp_rw [mul_neg, integral_neg]
  rw [ht, newton_radial_flux hs hc, neg_neg]

theorem euclidean_newton_poisson : NewtonPotentialPoisson :=
  newtonPotentialPoisson_of_point newton_point_law

end ThermalCrystals
