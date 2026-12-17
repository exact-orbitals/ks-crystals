import ThermalCrystals.Ground.CornerParentSplit
import ThermalCrystals.Ground.AxisBootstrapHarmonic

/-!
# The corner parent: the Green identity across the axes (node S2d.1)

For every chart test `φ` (smooth, compact support in `ball 0 L`),
`∫ Δφ · (F·D_v + S) = ∫ φ · cornerParent_splitLaplacian (F·D_v + S)` over `ball 0 L`.

Method. `F·D_v + S` is a sum of twelve products `(f(X) g(y)) • c`, with `f(X) = ‖X‖^p`
(`p = 0, 2, 4, 5`) and `g(y) = h(‖y‖) yᵢ` (`h = e^{−ζs/2}, s³, s⁵`). Each factor has the form
`h(‖x‖)(a + l x)`; replacing `‖x‖` by `√(‖x‖² + ε²)` gives smooth factors whose values and
Laplacians are bounded on balls uniformly in `ε ∈ (0, 1)` and converge off the origin. AX's
`integral_laplacian_test` applies to the smooth products, and dominated convergence passes to
`ε → 0`. The axes `X = 0` and `y = 0` are null sets of the chart.
-/

noncomputable section
open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Topology ContDiff Laplacian
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

/-! ## Separated products on the chart -/

/-- The product instance, named: the default instance search for it times out here. -/
private theorem chartContinuousSMul {d : ℕ} : ContinuousSMul ℝ (Chart d) :=
  @Prod.continuousSMul ℝ _ _ _ _ _ _ _ _ _

attribute [local instance] chartContinuousSMul

private theorem laplacian_basisFun_eq {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin m)) :
    Δ f x = ∑ i, fderiv ℝ (fun w => fderiv ℝ f w (EuclideanSpace.basisFun (Fin m) ℝ i)) x
      (EuclideanSpace.basisFun (Fin m) ℝ i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have F1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have ev := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)).hasFDerivAt.comp
    x F1.hasFDerivAt
  rw [show (fun w => fderiv ℝ f w (EuclideanSpace.basisFun (Fin m) ℝ i)) =
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)) ∘ fderiv ℝ f from rfl,
    ev.fderiv]
  rfl

private theorem fderiv_sep_inl {d : ℕ} {f : Dim (2*d+1) → ℝ} {g : Dim 1 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Chart d) (v : Dim (2*d+1)) :
    fderiv ℝ (fun w : Chart d => f w.1 * g w.2) z (v, 0) = fderiv ℝ f z.1 v * g z.2 := by
  have h := ((hf z.1).hasFDerivAt.comp z (hasFDerivAt_fst (p := z))).mul
    ((hg z.2).hasFDerivAt.comp z (hasFDerivAt_snd (p := z)))
  have e : fderiv ℝ (fun w : Chart d => f w.1 * g w.2) z = _ := h.fderiv
  rw [e]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, smul_eq_mul, Function.comp_apply, mul_zero, zero_add]
  ring

private theorem fderiv_sep_inr {d : ℕ} {f : Dim (2*d+1) → ℝ} {g : Dim 1 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Chart d) (v : Dim 1) :
    fderiv ℝ (fun w : Chart d => f w.1 * g w.2) z (0, v) = f z.1 * fderiv ℝ g z.2 v := by
  have h := ((hf z.1).hasFDerivAt.comp z (hasFDerivAt_fst (p := z))).mul
    ((hg z.2).hasFDerivAt.comp z (hasFDerivAt_snd (p := z)))
  have e : fderiv ℝ (fun w : Chart d => f w.1 * g w.2) z = _ := h.fderiv
  rw [e]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, smul_eq_mul, Function.comp_apply, mul_zero, add_zero]

/-- The chart Laplacian of a smooth separated product `f(X) g(y)`. -/
theorem cornerParentGreen_cartesianLaplacian_sep {d : ℕ} {f : Dim (2*d+1) → ℝ} {g : Dim 1 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Chart d) :
    cartesianLaplacian (fun w : Chart d => f w.1 * g w.2) z = Δ f z.1 * g z.2 + f z.1 * Δ g z.2 := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have df' (v : Dim (2*d+1)) : Differentiable ℝ (fun x => fderiv ℝ f x v) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have dg' (v : Dim 1) : Differentiable ℝ (fun y => fderiv ℝ g y v) :=
    ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have hinl (j : Fin (2*d+3)) :
      fderiv ℝ (fun w => fderiv ℝ (fun w : Chart d => f w.1 * g w.2) w (axis (.inl j))) z
          (axis (.inl j)) =
        fderiv ℝ (fun x => fderiv ℝ f x (EuclideanSpace.basisFun _ ℝ j)) z.1
          (EuclideanSpace.basisFun _ ℝ j) * g z.2 := by
    have e : (fun w => fderiv ℝ (fun w : Chart d => f w.1 * g w.2) w (axis (.inl j))) =
        fun w : Chart d => (fun x => fderiv ℝ f x (EuclideanSpace.basisFun _ ℝ j)) w.1 * g w.2 :=
      funext fun w => fderiv_sep_inl df dg w _
    rw [e]
    exact fderiv_sep_inl (df' _) dg z _
  have hinr (j : Fin 3) :
      fderiv ℝ (fun w => fderiv ℝ (fun w : Chart d => f w.1 * g w.2) w (axis (.inr j))) z
          (axis (.inr j)) =
        f z.1 * fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.basisFun _ ℝ j)) z.2
          (EuclideanSpace.basisFun _ ℝ j) := by
    have e : (fun w => fderiv ℝ (fun w : Chart d => f w.1 * g w.2) w (axis (.inr j))) =
        fun w : Chart d => f w.1 * (fun y => fderiv ℝ g y (EuclideanSpace.basisFun _ ℝ j)) w.2 :=
      funext fun w => fderiv_sep_inr df dg w _
    rw [e]
    exact fderiv_sep_inr df (dg' _) z _
  rw [cartesianLaplacian, Fintype.sum_sum_type]
  congr 1
  · rw [laplacian_basisFun_eq hf, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hinl j
  · rw [laplacian_basisFun_eq hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hinr j

/-! ## Regular factors and the Green identity for one product -/

/-- A real factor on a Euclidean space that is `C²` off the origin and is the limit, off the
origin, of smooth functions `F ε` (`ε → 0⁺`) whose Laplacians converge to its Laplacian, with
values and Laplacians bounded on each ball uniformly in `ε ∈ (0, 1)`. -/
def cornerParentGreen_Regular {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ x, x ≠ 0 → ContDiffAt ℝ 2 f x) ∧
  ∃ F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ,
    (∀ ε, 0 < ε → ContDiff ℝ ∞ (F ε)) ∧
    (∀ x, x ≠ 0 → Tendsto (fun ε => F ε x) (𝓝[>] 0) (𝓝 (f x))) ∧
    (∀ x, x ≠ 0 → Tendsto (fun ε => Δ (F ε) x) (𝓝[>] 0) (𝓝 (Δ f x))) ∧
    ∀ L : ℝ, ∃ M : ℝ, ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x, x ≠ 0 → ‖x‖ < L → |F ε x| ≤ M ∧ |Δ (F ε) x| ≤ M

/-- The two axes `X = 0` and `y = 0` of the chart are null. -/
theorem cornerParentGreen_ae_off_axes (d : ℕ) :
    ∀ᵐ z ∂(volume : Measure (Chart d)), z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Dim (2*d+1))))
    (ν := (volume : Measure (Dim 1)))).ae (Measure.ae_ne volume 0)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Dim (2*d+1))))
    (ν := (volume : Measure (Dim 1)))).ae (Measure.ae_ne volume 0)
  filter_upwards [h1, h2] with z h1 h2 using ⟨h1, h2⟩

private theorem continuous_laplacian_of_smooth {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) ℝ)]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (hf.continuous_iteratedFDeriv (m := 2) (by simp))

/-- The Green identity for one product `f(X) g(y)` of regular factors, with the integrability
of both integrands. -/
theorem cornerParentGreen_product {d : ℕ} {f : Dim (2*d+1) → ℝ} {g : Dim 1 → ℝ}
    (hf : cornerParentGreen_Regular f) (hg : cornerParentGreen_Regular g)
    {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {L : ℝ}
    (hL : tsupport φ ⊆ ball 0 L) :
    Integrable (fun z : Chart d => AxisBootstrap.laplacian φ z * (f z.1 * g z.2))
      (volume.restrict (ball 0 L)) ∧
    Integrable (fun z : Chart d => φ z * (Δ f z.1 * g z.2 + f z.1 * Δ g z.2))
      (volume.restrict (ball 0 L)) ∧
    (∫ z in ball 0 L, AxisBootstrap.laplacian φ z * (f z.1 * g z.2)) =
      ∫ z in ball 0 L, φ z * (Δ f z.1 * g z.2 + f z.1 * Δ g z.2) := by
  obtain ⟨-, F, hFs, hF0, hF2, hFb⟩ := hf
  obtain ⟨-, G, hGs, hG0, hG2, hGb⟩ := hg
  obtain ⟨Mf, hMf⟩ := hFb L
  obtain ⟨Mg, hMg⟩ := hGb L
  let μ : Measure (Chart d) := volume.restrict (ball 0 L)
  let _ : (volume : Measure (Chart d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hlap : Continuous (laplacian φ) := (cartesianLaplacian_smooth hφ).continuous
  have hlapc : HasCompactSupport (laplacian φ) :=
    hc.mono' ((subset_tsupport _).trans (laplacian_tsupport φ))
  obtain ⟨Cl, hCl⟩ := hlap.bounded_above_of_compact_support hlapc
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hae : ∀ᵐ z ∂μ, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ ‖z.1‖ < L ∧ ‖z.2‖ < L := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (cornerParentGreen_ae_off_axes d)] with z hz h
    exact ⟨h.1, h.2, lt_of_le_of_lt (norm_fst_le z) (mem_ball_zero_iff.1 hz),
      lt_of_le_of_lt (norm_snd_le z) (mem_ball_zero_iff.1 hz)⟩
  let εs : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 2)
  have hεs (n : ℕ) : εs n ∈ Ioo (0:ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hεt : Tendsto εs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hεs n).1⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let A : ℕ → Chart d → ℝ := fun n z => laplacian φ z * (F (εs n) z.1 * G (εs n) z.2)
  let B : ℕ → Chart d → ℝ := fun n z =>
    φ z * (Δ (F (εs n)) z.1 * G (εs n) z.2 + F (εs n) z.1 * Δ (G (εs n)) z.2)
  have hAc (n : ℕ) : Continuous (A n) :=
    hlap.mul (((hFs _ (hεs n).1).continuous.comp continuous_fst).mul
      ((hGs _ (hεs n).1).continuous.comp continuous_snd))
  have hBc (n : ℕ) : Continuous (B n) :=
    hφ.continuous.mul
      ((((continuous_laplacian_of_smooth (hFs _ (hεs n).1)).comp continuous_fst).mul
        ((hGs _ (hεs n).1).continuous.comp continuous_snd)).add
      (((hFs _ (hεs n).1).continuous.comp continuous_fst).mul
        ((continuous_laplacian_of_smooth (hGs _ (hεs n).1)).comp continuous_snd)))
  have hAB (n : ℕ) : ∫ z, A n z ∂μ = ∫ z, B n z ∂μ := by
    have hFn := hFs _ (hεs n).1
    have hGn := hGs _ (hεs n).1
    have hP : ContDiff ℝ ∞ (fun w : Chart d => F (εs n) w.1 * G (εs n) w.2) :=
      (hFn.comp contDiff_fst).mul (hGn.comp contDiff_snd)
    have key := integral_laplacian_test hφ hc hP
    simp only [cornerParentGreen_cartesianLaplacian_sep hFn hGn, smul_eq_mul] at key
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact key
    · intro z hz
      simp only [B, image_eq_zero_of_notMem_tsupport (fun h => hz (hL h)), zero_mul]
    · intro z hz
      simp only [A, image_eq_zero_of_notMem_tsupport
        (fun h => hz (hL (laplacian_tsupport φ h))), zero_mul]
  have hAb : ∀ n, ∀ᵐ z ∂μ, ‖A n z‖ ≤ Cl * (Mf * Mg) := by
    intro n
    filter_upwards [hae] with z ⟨h1, h2, h3, h4⟩
    have e1 := hMf _ (hεs n) _ h1 h3
    have e2 := hMg _ (hεs n) _ h2 h4
    have c1 := hCl z
    simp only [A, Real.norm_eq_abs, abs_mul] at c1 ⊢
    exact mul_le_mul c1 (mul_le_mul e1.1 e2.1 (abs_nonneg _) ((abs_nonneg _).trans e1.1))
      (by positivity) ((abs_nonneg _).trans c1)
  have hBb : ∀ n, ∀ᵐ z ∂μ, ‖B n z‖ ≤ Cφ * (Mf * Mg + Mf * Mg) := by
    intro n
    filter_upwards [hae] with z ⟨h1, h2, h3, h4⟩
    have e1 := hMf _ (hεs n) _ h1 h3
    have e2 := hMg _ (hεs n) _ h2 h4
    have c1 := hCφ z
    have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans e1.1
    simp only [B, Real.norm_eq_abs, abs_mul] at c1 ⊢
    refine mul_le_mul c1 ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      ((abs_nonneg _).trans c1)
    · rw [abs_mul]; exact mul_le_mul e1.2 e2.1 (abs_nonneg _) hMf0
    · rw [abs_mul]; exact mul_le_mul e1.1 e2.2 (abs_nonneg _) hMf0
  have hAl : ∀ᵐ z ∂μ, Tendsto (fun n => A n z) atTop
      (𝓝 (laplacian φ z * (f z.1 * g z.2))) := by
    filter_upwards [hae] with z ⟨h1, h2, _⟩
    exact tendsto_const_nhds.mul (((hF0 _ h1).comp hεt).mul ((hG0 _ h2).comp hεt))
  have hBl : ∀ᵐ z ∂μ, Tendsto (fun n => B n z) atTop
      (𝓝 (φ z * (Δ f z.1 * g z.2 + f z.1 * Δ g z.2))) := by
    filter_upwards [hae] with z ⟨h1, h2, _⟩
    exact tendsto_const_nhds.mul ((((hF2 _ h1).comp hεt).mul ((hG0 _ h2).comp hεt)).add
      (((hF0 _ h1).comp hεt).mul ((hG2 _ h2).comp hεt)))
  have T1 := tendsto_integral_filter_of_dominated_convergence (μ := μ) _
    (Eventually.of_forall fun n => (hAc n).aestronglyMeasurable) (Eventually.of_forall hAb)
    (integrable_const _) hAl
  have T2 := tendsto_integral_filter_of_dominated_convergence (μ := μ) _
    (Eventually.of_forall fun n => (hBc n).aestronglyMeasurable) (Eventually.of_forall hBb)
    (integrable_const _) hBl
  refine ⟨?_, ?_, tendsto_nhds_unique T1 (T2.congr fun n => (hAB n).symm)⟩
  · refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hAc n).aestronglyMeasurable) hAl) (Cl * (Mf * Mg)) ?_
    filter_upwards [hAl, ae_all_iff.2 hAb] with z hz hb
    exact le_of_tendsto' hz.norm hb
  · refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hBc n).aestronglyMeasurable) hBl) (Cφ * (Mf * Mg + Mf * Mg)) ?_
    filter_upwards [hBl, ae_all_iff.2 hBb] with z hz hb
    exact le_of_tendsto' hz.norm hb

/-! ## Regularized profile factors `h(‖x‖)(a + l x)` -/

/-- The factor `h(‖x‖)(a + l x)` with `‖x‖` replaced by `√(‖x‖² + ε²)`. -/
private def regProfile {m : ℕ} (h : ℝ → ℝ) (a : ℝ) (l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  h (√(‖x‖^2 + ε^2)) * (a + l x)

/-- The Laplacian of `regProfile` off the origin. -/
private def regLap {m : ℕ} (h : ℝ → ℝ) (a : ℝ) (l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x‖^2 / √(‖x‖^2 + ε^2)^2 * deriv (deriv h) (√(‖x‖^2 + ε^2)) * (a + l x) -
    ‖x‖^2 / √(‖x‖^2 + ε^2)^2 *
      (deriv h (√(‖x‖^2 + ε^2)) / √(‖x‖^2 + ε^2) * (a + l x)) +
    m * (deriv h (√(‖x‖^2 + ε^2)) / √(‖x‖^2 + ε^2) * (a + l x)) +
    2 * (deriv h (√(‖x‖^2 + ε^2)) / √(‖x‖^2 + ε^2) * l x)

private theorem hasDerivAt_sqrt_shift (ε : ℝ) {s : ℝ} (hs : 0 < s + ε^2) :
    HasDerivAt (fun s => √(s + ε^2)) (1 / (2 * √(s + ε^2))) s := by
  have := (Real.hasDerivAt_sqrt hs.ne').comp s ((hasDerivAt_id s).add_const (ε^2))
  exact this.congr_deriv (by simp)

private theorem laplacian_regProfile {m : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ)
    (l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (ε : ℝ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    Δ (regProfile h a l ε) x = regLap h a l ε x := by
  have h1d : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have hd (r : ℝ) : HasDerivAt h (deriv h r) r := ((hh.differentiable (by simp)) r).hasDerivAt
  have hdd (r : ℝ) : HasDerivAt (deriv h) (deriv (deriv h) r) r :=
    ((h1d.differentiable (by simp)) r).hasDerivAt
  have ht : 0 < ‖x‖^2 := by have := norm_pos_iff.2 hx; positivity
  have htε : 0 < ‖x‖^2 + ε^2 := by positivity
  let g : ℝ → ℝ := fun s => h (√(s + ε^2))
  let dg : ℝ → ℝ := fun s => deriv h (√(s + ε^2)) / (2 * √(s + ε^2))
  let ddg : ℝ → ℝ := fun s =>
    (deriv (deriv h) (√(s + ε^2)) - deriv h (√(s + ε^2)) / √(s + ε^2)) / (4 * (s + ε^2))
  have reg : ContDiffAt ℝ 2 g (‖x‖^2) := by
    have hadd : ContDiffAt ℝ 2 (fun s : ℝ => s + ε^2) (‖x‖^2) := contDiffAt_id.add contDiffAt_const
    have hs : ContDiffAt ℝ 2 (fun s : ℝ => √(s + ε^2)) (‖x‖^2) :=
      hadd.sqrt htε.ne'
    exact (hh.of_le (by simp)).contDiffAt.comp _ hs
  have h1 : ∀ s > 0, HasDerivAt g (dg s) s := by
    intro s hs
    have hs' : 0 < s + ε^2 := by positivity
    exact ((hd _).comp s (hasDerivAt_sqrt_shift ε hs')).congr_deriv (by simp only [dg]; ring)
  have h2 : HasDerivAt dg (ddg (‖x‖^2)) (‖x‖^2) := by
    have hR := Real.sqrt_pos.2 htε
    have hsq := hasDerivAt_sqrt_shift ε htε
    have q := ((hdd _).comp _ hsq).div (hsq.const_mul 2) (by positivity)
    refine q.congr_deriv ?_
    have e2 : √(‖x‖^2 + ε^2)^2 = ‖x‖^2 + ε^2 := Real.sq_sqrt htε.le
    simp only [ddg, Function.comp_apply]
    set R := √(‖x‖^2 + ε^2)
    rw [← e2]
    field_simp
    ring
  have form := laplacian_radialAffine a l hx reg h1 h2
  change Δ (radialAffine g a l) x = _
  rw [form]
  have hR := Real.sqrt_pos.2 htε
  have e2 : √(‖x‖^2 + ε^2)^2 = ‖x‖^2 + ε^2 := Real.sq_sqrt htε.le
  simp only [regLap, dg, ddg]
  set R := √(‖x‖^2 + ε^2)
  rw [← e2]
  field_simp
  ring

/-- `h(‖x‖)(a + l x)` is a regular factor when `h` is smooth on `ℝ` and `a h'(r) = O(r)` as
`r → 0⁺`. The regularization is `h(√(‖x‖² + ε²))(a + l x)`. -/
theorem cornerParentGreen_regular_profile {m : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ)
    (l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hd : ∀ ρ : ℝ, ∃ C : ℝ, ∀ r, 0 < r → r ≤ ρ → |a| * |deriv h r| ≤ C * r) :
    cornerParentGreen_Regular (fun x : EuclideanSpace ℝ (Fin m) => h ‖x‖ * (a + l x)) := by
  have h1d : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have h2d : ContDiff ℝ ∞ (deriv (deriv h)) := (contDiff_infty_iff_deriv.mp h1d).2
  have hc0 := hh.continuous
  have hc1 := h1d.continuous
  have hc2 := h2d.continuous
  have e0 : regProfile h a l 0 = fun x => h ‖x‖ * (a + l x) := by
    funext x; simp [regProfile, Real.sqrt_sq (norm_nonneg x)]
  refine ⟨fun x hx => ?_, regProfile h a l, fun ε hε => ?_, fun x hx => ?_, fun x hx => ?_,
    fun L => ?_⟩
  · exact ((hh.of_le (by simp)).contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul
      (contDiffAt_const.add l.contDiff.contDiffAt)
  · have hpos : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖^2 + ε^2 ≠ 0 := fun x => by positivity
    show ContDiff ℝ ∞ (fun x => h (√(‖x‖^2 + ε^2)) * (a + l x))
    exact (hh.comp (((contDiff_norm_sq ℝ).add contDiff_const).sqrt hpos)).mul
      (contDiff_const.add l.contDiff)
  · have hcont : ContinuousAt (fun ε : ℝ => regProfile h a l ε x) 0 := by
      unfold regProfile; fun_prop
    have := hcont.tendsto
    rw [show regProfile h a l 0 x = h ‖x‖ * (a + l x) from congrFun e0 x] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  · have hR0 : √(‖x‖^2 + (0:ℝ)^2) ≠ 0 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg x)]
      exact norm_ne_zero_iff.2 hx
    have hR0' : √(‖x‖^2 + (0:ℝ)^2)^2 ≠ 0 := pow_ne_zero 2 hR0
    have hcont : ContinuousAt (fun ε : ℝ => regLap h a l ε x) 0 := by
      unfold regLap; fun_prop (disch := assumption)
    have := hcont.tendsto
    rw [← laplacian_regProfile hh a l 0 hx, e0] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (this.congr fun ε => (laplacian_regProfile hh a l ε hx).symm)
  · set ρ := √(L^2 + 1)
    obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc0.continuousOn (s := Icc 0 ρ))
    obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc1.continuousOn (s := Icc 0 ρ))
    obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc2.continuousOn (s := Icc 0 ρ))
    obtain ⟨C, hC⟩ := hd ρ
    refine ⟨max (K0 * (|a| + ‖l‖ * L))
      (K2 * (|a| + ‖l‖ * L) + (C + K1 * ‖l‖) + m * (C + K1 * ‖l‖) + 2 * (K1 * ‖l‖)),
      fun ε hε x hx hxL => ?_⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hR2 : √(‖x‖^2 + ε^2)^2 = ‖x‖^2 + ε^2 := Real.sq_sqrt (by positivity)
    have hRpos : 0 < √(‖x‖^2 + ε^2) := Real.sqrt_pos.2 (by positivity)
    have hxR : ‖x‖ ≤ √(‖x‖^2 + ε^2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hRρ : √(‖x‖^2 + ε^2) ≤ ρ := Real.sqrt_le_sqrt (by nlinarith [hε.1, hε.2])
    set R := √(‖x‖^2 + ε^2)
    have hRI : R ∈ Icc 0 ρ := ⟨hRpos.le, hRρ⟩
    have b0 : |h R| ≤ K0 := by simpa using hK0 R hRI
    have b1 : |deriv h R| ≤ K1 := by simpa using hK1 R hRI
    have b2 : |deriv (deriv h) R| ≤ K2 := by simpa using hK2 R hRI
    have bC : |a| * |deriv h R| ≤ C * R := hC R hRpos hRρ
    have blx : |l x| ≤ ‖l‖ * ‖x‖ := by simpa using l.le_opNorm x
    have bl : |l x| ≤ ‖l‖ * R := blx.trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg _))
    have bl' : |l x| ≤ ‖l‖ * L := blx.trans (mul_le_mul_of_nonneg_left hxL.le (norm_nonneg _))
    have bA : |a + l x| ≤ |a| + ‖l‖ * L := (abs_add_le _ _).trans (by linarith)
    have hK1 : 0 ≤ K1 := (abs_nonneg _).trans b1
    have hK2 : 0 ≤ K2 := (abs_nonneg _).trans b2
    have bu : |deriv h R / R * (a + l x)| ≤ C + K1 * ‖l‖ := by
      rw [abs_mul, abs_div, abs_of_pos hRpos, div_mul_eq_mul_div, div_le_iff₀ hRpos]
      calc |deriv h R| * |a + l x| ≤ |deriv h R| * (|a| + |l x|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ = |a| * |deriv h R| + |deriv h R| * |l x| := by ring
        _ ≤ C * R + K1 * (‖l‖ * R) := add_le_add bC (mul_le_mul b1 bl (abs_nonneg _) hK1)
        _ = (C + K1 * ‖l‖) * R := by ring
    have bw : |deriv h R / R * l x| ≤ K1 * ‖l‖ := by
      rw [abs_mul, abs_div, abs_of_pos hRpos, div_mul_eq_mul_div, div_le_iff₀ hRpos]
      calc |deriv h R| * |l x| ≤ K1 * (‖l‖ * R) := mul_le_mul b1 bl (abs_nonneg _) hK1
        _ = K1 * ‖l‖ * R := by ring
    have hτ0 : 0 ≤ ‖x‖^2 / R^2 := by positivity
    have hτ1 : ‖x‖^2 / R^2 ≤ 1 := by
      rw [div_le_one (by positivity), hR2]; nlinarith
    constructor
    · refine le_trans ?_ (le_max_left _ _)
      show |h R * (a + l x)| ≤ _
      rw [abs_mul]
      exact mul_le_mul b0 bA (abs_nonneg _) ((abs_nonneg _).trans b0)
    · refine le_trans ?_ (le_max_right _ _)
      rw [laplacian_regProfile hh a l ε hx]
      show |‖x‖^2 / R^2 * deriv (deriv h) R * (a + l x) -
          ‖x‖^2 / R^2 * (deriv h R / R * (a + l x)) +
          m * (deriv h R / R * (a + l x)) + 2 * (deriv h R / R * l x)| ≤ _
      have t1 : |‖x‖^2 / R^2 * deriv (deriv h) R * (a + l x)| ≤ K2 * (|a| + ‖l‖ * L) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hτ0]
        calc ‖x‖^2 / R^2 * |deriv (deriv h) R| * |a + l x| ≤ 1 * K2 * (|a| + ‖l‖ * L) :=
              mul_le_mul (mul_le_mul hτ1 b2 (abs_nonneg _) zero_le_one) bA (abs_nonneg _)
                (by positivity)
          _ = _ := by ring
      have t2 : |‖x‖^2 / R^2 * (deriv h R / R * (a + l x))| ≤ C + K1 * ‖l‖ := by
        rw [abs_mul, abs_of_nonneg hτ0]
        calc ‖x‖^2 / R^2 * |deriv h R / R * (a + l x)| ≤ 1 * (C + K1 * ‖l‖) :=
              mul_le_mul hτ1 bu (abs_nonneg _) zero_le_one
          _ = _ := by ring
      have t3 : |(m:ℝ) * (deriv h R / R * (a + l x))| ≤ m * (C + K1 * ‖l‖) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        exact mul_le_mul_of_nonneg_left bu (Nat.cast_nonneg m)
      have t4 : |2 * (deriv h R / R * l x)| ≤ 2 * (K1 * ‖l‖) := by
        rw [abs_mul, abs_two]; linarith
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [neg_abs_le (‖x‖^2 / R^2 * deriv (deriv h) R * (a + l x)),
          le_abs_self (‖x‖^2 / R^2 * (deriv h R / R * (a + l x))),
          neg_abs_le ((m:ℝ) * (deriv h R / R * (a + l x))),
          neg_abs_le (2 * (deriv h R / R * l x))]
      · linarith [le_abs_self (‖x‖^2 / R^2 * deriv (deriv h) R * (a + l x)),
          neg_abs_le (‖x‖^2 / R^2 * (deriv h R / R * (a + l x))),
          le_abs_self ((m:ℝ) * (deriv h R / R * (a + l x))),
          le_abs_self (2 * (deriv h R / R * l x))]

/-- The radial power `‖x‖^p`, `p ≠ 1`, is a regular factor. -/
theorem cornerParentGreen_regular_pow {m : ℕ} (p : ℕ) (hp : p ≠ 1) :
    cornerParentGreen_Regular (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖^p) := by
  have hh : ContDiff ℝ ∞ (fun r : ℝ => r^p) := contDiff_id.pow p
  have key := cornerParentGreen_regular_profile hh 1 (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (fun ρ => ⟨p * ρ^(p-2), fun r hr hrρ => ?_⟩)
  · have e : (fun x : EuclideanSpace ℝ (Fin m) =>
        ‖x‖^p * (1 + (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x)) = fun x => ‖x‖^p := by
      funext x; simp
    rwa [e] at key
  · rw [(hasDerivAt_pow p r).deriv, abs_one, one_mul]
    rcases Nat.lt_or_ge p 2 with h2 | h2
    · have : p = 0 := by omega
      subst this; simp
    · have e : r^(p-1) = r^(p-2) * r := by
        rw [← pow_succ]; congr 1; omega
      rw [e, abs_of_nonneg (by positivity)]
      calc (p:ℝ) * (r^(p-2) * r) = p * r^(p-2) * r := by ring
        _ ≤ p * ρ^(p-2) * r := by gcongr
      
/-- The dipole factor `h(‖y‖) yᵢ` with `h` smooth on `ℝ` is a regular factor. -/
theorem cornerParentGreen_regular_dipole {m : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin m) :
    cornerParentGreen_Regular (fun y : EuclideanSpace ℝ (Fin m) => h ‖y‖ * y i) := by
  have key := cornerParentGreen_regular_profile hh 0 (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (fun ρ => ⟨0, fun r _ _ => by simp⟩)
  have e : (fun y : EuclideanSpace ℝ (Fin m) =>
      h ‖y‖ * (0 + (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) y)) =
      fun y => h ‖y‖ * y i := by
    funext y; simp
  rwa [e] at key

/-! ## Chart functions obeying the Green identity -/

/-- A complex chart function whose slices are `C²` off the axes and which obeys the Green
identity `∫ Δφ · w = ∫ φ · cornerParent_splitLaplacian w` over `ball 0 L` against every chart
test supported in that ball, with integrable integrands. -/
def cornerParentGreen_Good {k : ℕ} (w : Chart k → ℂ) : Prop :=
  (∀ z : Chart k, z.1 ≠ 0 → z.2 ≠ 0 →
    ContDiffAt ℝ 2 (fun x : Space (2*k+1+2) => w (x, z.2)) z.1 ∧
    ContDiffAt ℝ 2 (fun y : Space 3 => w (z.1, y)) z.2) ∧
  ∀ (L : ℝ) (φ : Chart k → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 L →
    Integrable (fun z => AxisBootstrap.laplacian φ z • w z) (volume.restrict (ball 0 L)) ∧
    Integrable (fun z => φ z • cornerParent_splitLaplacian w z) (volume.restrict (ball 0 L)) ∧
    (∫ z in ball 0 L, AxisBootstrap.laplacian φ z • w z) =
      ∫ z in ball 0 L, φ z • cornerParent_splitLaplacian w z

/-- The Green identity passes to sums. -/
theorem cornerParentGreen_Good.add {k : ℕ} {w₁ w₂ : Chart k → ℂ}
    (h₁ : cornerParentGreen_Good w₁) (h₂ : cornerParentGreen_Good w₂) :
    cornerParentGreen_Good (fun z => w₁ z + w₂ z) := by
  have hsplit : ∀ z : Chart k, z.1 ≠ 0 → z.2 ≠ 0 →
      cornerParent_splitLaplacian (fun z => w₁ z + w₂ z) z =
        cornerParent_splitLaplacian w₁ z + cornerParent_splitLaplacian w₂ z := by
    intro z hz1 hz2
    obtain ⟨a1, b1⟩ := h₁.1 z hz1 hz2
    obtain ⟨a2, b2⟩ := h₂.1 z hz1 hz2
    unfold cornerParent_splitLaplacian
    rw [show (fun x : Space (2*k+1+2) => w₁ (x, z.2) + w₂ (x, z.2)) =
        (fun x => w₁ (x, z.2)) + (fun x => w₂ (x, z.2)) from rfl, a1.laplacian_add a2,
      show (fun y : Space 3 => w₁ (z.1, y) + w₂ (z.1, y)) =
        (fun y => w₁ (z.1, y)) + (fun y => w₂ (z.1, y)) from rfl, b1.laplacian_add b2]
    ring
  refine ⟨fun z hz1 hz2 => ⟨(h₁.1 z hz1 hz2).1.add (h₂.1 z hz1 hz2).1,
    (h₁.1 z hz1 hz2).2.add (h₂.1 z hz1 hz2).2⟩, fun L φ hφ hc hL => ?_⟩
  obtain ⟨i1, j1, e1⟩ := h₁.2 L φ hφ hc hL
  obtain ⟨i2, j2, e2⟩ := h₂.2 L φ hφ hc hL
  have hae : (fun z => φ z • cornerParent_splitLaplacian (fun z => w₁ z + w₂ z) z) =ᵐ[volume.restrict (ball 0 L)]
      fun z => φ z • cornerParent_splitLaplacian w₁ z + φ z • cornerParent_splitLaplacian w₂ z := by
    filter_upwards [ae_restrict_of_ae (cornerParentGreen_ae_off_axes k)] with z hz
    rw [hsplit z hz.1 hz.2, smul_add]
  refine ⟨?_, (j1.add j2).congr hae.symm, ?_⟩
  · simp only [smul_add]; exact i1.add i2
  · rw [integral_congr_ae hae, integral_add j1 j2, ← e1, ← e2, ← integral_add i1 i2]
    simp only [smul_add]

/-- Sums over `Fin 3`. -/
theorem cornerParentGreen_Good.sum_three {k : ℕ} {w : Fin 3 → Chart k → ℂ}
    (h : ∀ i, cornerParentGreen_Good (w i)) : cornerParentGreen_Good (fun z => ∑ i, w i z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem laplacian_mul_smul {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hf : ContDiffAt ℝ 2 f x) (b : ℝ) (c : ℂ) :
    Δ (fun y => (f y * b) • c) x = (Δ f x * b) • c := by
  have e : (fun y => (f y * b) • c) = ((ContinuousLinearMap.id ℝ ℝ).smulRight (b • c)) ∘ f := by
    funext y; simp [mul_smul]
  rw [e, hf.laplacian_CLM_comp_left]
  simp [mul_smul]

/-- A product `(f(X) g(y)) • c` of regular factors obeys the Green identity. -/
theorem cornerParentGreen_good_product {k : ℕ} {f : Space (2*k+1+2) → ℝ} {g : Space 3 → ℝ}
    (hf : cornerParentGreen_Regular f) (hg : cornerParentGreen_Regular g) (c : ℂ) :
    cornerParentGreen_Good (fun z : Chart k => (f z.1 * g z.2) • c) := by
  have hsplit : ∀ z : Chart k, z.1 ≠ 0 → z.2 ≠ 0 →
      cornerParent_splitLaplacian (fun z : Chart k => (f z.1 * g z.2) • c) z =
        (Δ f z.1 * g z.2 + f z.1 * Δ g z.2) • c := by
    intro z h1 h2
    unfold cornerParent_splitLaplacian
    dsimp only
    have e : (fun y : Space 3 => (f z.1 * g y) • c) = fun y => (g y * f z.1) • c := by
      funext y; rw [mul_comm]
    rw [laplacian_mul_smul (hf.1 _ h1), e, laplacian_mul_smul (hg.1 _ h2), add_smul,
      mul_comm (Δ g z.2)]
  refine ⟨fun z h1 h2 => ⟨?_, ?_⟩, fun L φ hφ hc hL => ?_⟩
  · show ContDiffAt ℝ 2 (fun x => (f x * g z.2) • c) z.1
    exact ((hf.1 _ h1).mul contDiffAt_const).smul contDiffAt_const
  · show ContDiffAt ℝ 2 (fun y => (f z.1 * g y) • c) z.2
    exact (contDiffAt_const.mul (hg.1 _ h2)).smul contDiffAt_const
  obtain ⟨I1, I2, E⟩ := cornerParentGreen_product (d := k) hf hg hφ hc hL
  have hae : (fun z => φ z • cornerParent_splitLaplacian (fun z : Chart k => (f z.1 * g z.2) • c) z)
      =ᵐ[volume.restrict (ball 0 L)]
      fun z => (φ z * (Δ f z.1 * g z.2 + f z.1 * Δ g z.2)) • c := by
    filter_upwards [ae_restrict_of_ae (cornerParentGreen_ae_off_axes k)] with z hz
    rw [hsplit z hz.1 hz.2, smul_smul]
  have hL' : (fun z : Chart k => AxisBootstrap.laplacian φ z • (f z.1 * g z.2) • c) =
      fun z => (AxisBootstrap.laplacian φ z * (f z.1 * g z.2)) • c := by
    funext z; rw [smul_smul]
  refine ⟨?_, (I2.smul_const c).congr hae.symm, ?_⟩
  · rw [hL']; exact I1.smul_const c
  · rw [integral_congr_ae hae, hL', integral_smul_const, integral_smul_const, E]

/-! ## The Green identity for `F·D_v + S` -/

/-- `F·D_v + S` as twelve products of regular factors. -/
theorem cornerParentGreen_good_subtraction (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) :
    cornerParentGreen_Good (cornerParent_subtraction k Z ζ α u) := by
  let n := 2*k+1+2
  let κ : ℝ := Z/((k:ℝ)+2)
  have hE : ContDiff ℝ ∞ (dipoleFactor ζ) := by
    change ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-ζ*t/2)); fun_prop
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => t^3) := contDiff_id.pow 3
  have h5 : ContDiff ℝ ∞ (fun t : ℝ => t^5) := contDiff_id.pow 5
  have hg : cornerParentGreen_Good (fun z : Chart k => ∑ i : Fin 3,
      ((((‖z.1‖^4 * (dipoleFactor ζ ‖z.2‖ * z.2 i)) • ((quartic n : ℂ) * (α - u) i) +
        (‖z.1‖^5 * (dipoleFactor ζ ‖z.2‖ * z.2 i)) • ((quintic n Z κ : ℂ) * (α - u) i)) +
        (‖z.1‖^2 * (‖z.2‖^3 * z.2 i)) • ((ζ * leading n / 18 : ℝ) * u i : ℂ)) +
        (‖z.1‖^0 * (‖z.2‖^5 * z.2 i)) • ((-(ζ / 360) : ℝ) * u i : ℂ))) := by
    refine cornerParentGreen_Good.sum_three fun i => ?_
    refine ((((cornerParentGreen_good_product (cornerParentGreen_regular_pow 4 (by norm_num))
      (cornerParentGreen_regular_dipole hE i) _).add
      (cornerParentGreen_good_product (cornerParentGreen_regular_pow 5 (by norm_num))
      (cornerParentGreen_regular_dipole hE i) _)).add
      (cornerParentGreen_good_product (cornerParentGreen_regular_pow 2 (by norm_num))
      (cornerParentGreen_regular_dipole h3 i) _)).add
      (cornerParentGreen_good_product (cornerParentGreen_regular_pow 0 (by norm_num))
      (cornerParentGreen_regular_dipole h5 i) _))
  convert hg using 1
  funext z
  simp only [cornerParent_subtraction, vectorSubtraction, radialFactor, correction,
    cornerParent_dipole_apply, Complex.real_smul, Fin.sum_univ_three]
  push_cast
  ring

/-- **Node S2d.1, the Green identity across the axes.** For every chart test `φ` (smooth, with
compact support in `ball 0 L`), `∫ Δφ · (F·D_v + S) = ∫ φ · (Δ_X + Δ_y)(F·D_v + S)` over
`ball 0 L`, where the right side uses Mathlib's Laplacian in each Euclidean factor. -/
theorem cornerParent_green_identity :
    ∀ (k : ℕ) (Z ζ L : ℝ) (α u : Fin 3 → ℂ) (φ : Chart k → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 L →
      (∫ z in ball 0 L, AxisBootstrap.laplacian φ z • cornerParent_subtraction k Z ζ α u z) =
        ∫ z in ball 0 L, φ z • cornerParent_splitLaplacian (cornerParent_subtraction k Z ζ α u) z :=
  fun k Z ζ L α u φ hφ hc hL =>
    ((cornerParentGreen_good_subtraction k Z ζ α u).2 L φ hφ hc hL).2.2

end ThermalCrystals.Ground
