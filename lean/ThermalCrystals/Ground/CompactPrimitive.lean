import ThermalCrystals.Ground.AngularHardy
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# Compact primitives of homogeneous harmonic polynomials
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

/-- The radially normalized angular factor `P(ξ) / ‖ξ‖ ^ m`. -/
def compactPrimitiveY (m : ℕ) (P : Phys → ℝ) (x : Phys) : ℝ :=
  P x / ‖x‖ ^ m

/-- The compactly supported angular test `η(‖ξ‖) Y(ξ)`. -/
def compactPrimitiveTest (m : ℕ) (P : Phys → ℝ) (η : ℝ → ℝ) (x : Phys) : ℝ :=
  η ‖x‖ * compactPrimitiveY m P x

/-- The weight whose radial primitive is used in the compact primitive. -/
def compactPrimitiveWeight (m : ℕ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (1 - (m : ℤ)) * η t

/-- `g(r) = ∫_r^{r₂} t^(1-m) η(t) dt`. -/
def compactPrimitiveRadial (m : ℕ) (η : ℝ → ℝ) (r₂ r : ℝ) : ℝ :=
  ∫ t in r..r₂, compactPrimitiveWeight m η t

/-- The compact primitive `χ(ξ) = P(ξ) g(‖ξ‖)`. -/
def compactPrimitive (m : ℕ) (P : Phys → ℝ) (η : ℝ → ℝ) (r₂ : ℝ) (x : Phys) : ℝ :=
  P x * compactPrimitiveRadial m η r₂ ‖x‖

private lemma eta_eq_zero_of_lt {η : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) (ht : t < r₁) : η t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => (not_le.mpr ht) (hs h).1

private lemma eta_eq_zero_of_gt {η : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) (ht : r₂ < t) : η t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => (not_le.mpr ht) (hs h).2

private lemma weight_eq_zero_of_lt {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) (ht : t < r₁) : compactPrimitiveWeight m η t = 0 := by
  simp [compactPrimitiveWeight, eta_eq_zero_of_lt hs ht]

private lemma weight_eq_zero_of_gt {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) (ht : r₂ < t) : compactPrimitiveWeight m η t = 0 := by
  simp [compactPrimitiveWeight, eta_eq_zero_of_gt hs ht]

private lemma weight_contDiff {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) :
    ContDiff ℝ ∞ (compactPrimitiveWeight m η) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < r₁
  · refine (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs'
    exact weight_eq_zero_of_lt hs hs'
  · have htpos : 0 < t := hr₁.trans_le (le_of_not_gt ht)
    exact ((analyticAt_id.zpow htpos.ne').contDiffAt).mul hη.contDiffAt

private lemma weight_hasDerivAt {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    (ht : 0 < t) :
    HasDerivAt (compactPrimitiveWeight m η)
      (((1 - (m : ℤ) : ℤ) : ℝ) * t ^ (1 - (m : ℤ) - 1) * η t +
        t ^ (1 - (m : ℤ)) * deriv η t) t := by
  exact ((hasDerivAt_zpow (1 - (m : ℤ)) t (Or.inl ht.ne')).mul
    ((hη.differentiable (by simp)) t).hasDerivAt)

private lemma radial_hasDerivAt {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) (r : ℝ) :
    HasDerivAt (compactPrimitiveRadial m η r₂) (-compactPrimitiveWeight m η r) r := by
  exact intervalIntegral.integral_hasDerivAt_left
    (a := r) (b := r₂) (f := compactPrimitiveWeight m η)
    ((weight_contDiff (m := m) hη hs hr₁).continuous.intervalIntegrable _ _)
    ((weight_contDiff (m := m) hη hs hr₁).continuous.stronglyMeasurableAtFilter volume (𝓝 r))
    (weight_contDiff (m := m) hη hs hr₁).continuous.continuousAt

private lemma radial_contDiff {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) :
    ContDiff ℝ ∞ (compactPrimitiveRadial m η r₂) := by
  have hd : deriv (compactPrimitiveRadial m η r₂) = fun r => -compactPrimitiveWeight m η r :=
    funext fun r => (radial_hasDerivAt hη hs hr₁ r).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun r => (radial_hasDerivAt hη hs hr₁ r).differentiableAt,
    (weight_contDiff hη hs hr₁).neg⟩

private lemma integral_weight_eq_zero {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ a b : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂)
    (hz : ∀ t ∈ uIoc a b, compactPrimitiveWeight m η t = 0) :
    (∫ t in a..b, compactPrimitiveWeight m η t) = 0 := by
  rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
  apply intervalIntegral.integral_congr_ae
  rw [ae_uIoc_iff]
  constructor
  · exact Eventually.of_forall fun t ht => hz t (Ioc_subset_uIoc ht)
  · exact Eventually.of_forall fun t ht => hz t (Ioc_subset_uIoc' ht)

private lemma radial_eq_zero {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ r : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) (hr : r₂ < r) : compactPrimitiveRadial m η r₂ r = 0 := by
  apply integral_weight_eq_zero hs
  intro t ht
  apply weight_eq_zero_of_gt hs
  have ht' := ht.1
  rw [min_eq_right hr.le] at ht'
  exact ht'

private lemma radial_eq_zero_of_mem {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ r : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) (hr : r₂ ≤ r) : compactPrimitiveRadial m η r₂ r = 0 := by
  rcases hr.eq_or_lt with heq | hlt
  · subst r
    simp [compactPrimitiveRadial]
  · exact radial_eq_zero hs hlt

private lemma radial_eq_of_lt {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ r : ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    (hr : r < r₁) : compactPrimitiveRadial m η r₂ r = compactPrimitiveRadial m η r₂ 0 := by
  have hz : (∫ t in r..0, compactPrimitiveWeight m η t) = 0 := by
    apply integral_weight_eq_zero hs
    intro t ht
    apply weight_eq_zero_of_lt hs
    exact lt_of_le_of_lt ht.2 (max_lt hr hr₁)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (f := compactPrimitiveWeight m η) (μ := volume)
    ((weight_contDiff (m := m) hη hs hr₁).continuous.intervalIntegrable r 0)
    ((weight_contDiff (m := m) hη hs hr₁).continuous.intervalIntegrable 0 r₂)
  change (∫ t in r..0, compactPrimitiveWeight m η t) + compactPrimitiveRadial m η r₂ 0 =
    compactPrimitiveRadial m η r₂ r at ha
  rw [hz, zero_add] at ha
  exact ha.symm

private lemma test_contDiff {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) :
    ContDiff ℝ ∞ (compactPrimitiveTest m P η) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Phys => (0 : ℝ)) 0).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Phys) hr₁] with y hy
    have hy' : ‖y‖ < r₁ := by simpa using hy
    simp [compactPrimitiveTest, eta_eq_zero_of_lt hs hy']
  · have hn : ContDiffAt ℝ ∞ (fun y : Phys => ‖y‖) x := contDiffAt_norm ℝ hx
    have hnorm : ‖x‖ ^ m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    exact (hη.contDiffAt.comp x hn).mul (hP.contDiffAt.div (hn.pow m) hnorm)

private lemma test_hasCompactSupport {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) : HasCompactSupport (compactPrimitiveTest m P η) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys) r₂) fun x hx => ?_
  have hx' : r₂ < ‖x‖ := by simpa using hx
  simp [compactPrimitiveTest, eta_eq_zero_of_gt hs hx']

/-- **P1.** The compact primitive is smooth and compactly supported. -/
theorem compactPrimitive_smooth {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) :
    ContDiff ℝ ∞ (compactPrimitive m P η r₂) ∧
      HasCompactSupport (compactPrimitive m P η r₂) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have he : compactPrimitive m P η r₂ =ᶠ[𝓝 0]
          fun y => compactPrimitiveRadial m η r₂ 0 * P y := by
        filter_upwards [ball_mem_nhds (0 : Phys) hr₁] with y hy
        have hy' : ‖y‖ < r₁ := by simpa using hy
        simp only [compactPrimitive]
        rw [radial_eq_of_lt hη hs hr₁ hy']
        ring
      exact (contDiffAt_const.mul hP.contDiffAt).congr_of_eventuallyEq he
    · exact hP.contDiffAt.mul ((radial_contDiff hη hs hr₁).contDiffAt.comp x
        (contDiffAt_norm ℝ hx))
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys) r₂) fun x hx => ?_
    have hx' : r₂ < ‖x‖ := by simpa using hx
    simp [compactPrimitive, radial_eq_zero hs hx']

local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

private lemma laplacian_eq_sum_dir {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (x : Phys) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (eb i)) x (eb i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f eb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

private lemma homogeneous_euler {m : ℕ} {P : Phys → ℝ}
    (hP : ContDiff ℝ ∞ P) (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x) (x : Phys) :
    fderiv ℝ P x x = (m : ℝ) * P x := by
  have hline : HasDerivAt (fun t : ℝ => P (t • x)) (fderiv ℝ P x x) 1 := by
    have hi : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hc := (hP.differentiable (by simp) (1 • x)).hasFDerivAt.comp_hasDerivAt 1 hi
    simpa only [one_smul, Function.comp_def] using hc
  have hpow : HasDerivAt (fun t : ℝ => t ^ m * P x) ((m : ℝ) * P x) 1 := by
    simpa using (hasDerivAt_pow m (1 : ℝ)).mul_const (P x)
  apply hline.unique
  apply hpow.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
  exact hhom t ht x

private lemma sum_fderiv_inner {m : ℕ} {P : Phys → ℝ}
    (hP : ContDiff ℝ ∞ P) (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x) (x : Phys) :
    ∑ i, fderiv ℝ P x (eb i) * inner ℝ (eb i) x = (m : ℝ) * P x := by
  have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' x
  calc
    ∑ i, fderiv ℝ P x (eb i) * inner ℝ (eb i) x =
        fderiv ℝ P x (∑ i, inner ℝ (eb i) x • eb i) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = fderiv ℝ P x x := by rw [hb]
    _ = (m : ℝ) * P x := homogeneous_euler hP hhom x

private lemma compactPrimitive_fderiv {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₂ : ℝ}
    {g : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    (heq : ∀ r, compactPrimitiveRadial m η r₂ r = g r)
    {x : Phys} (hx : x ≠ 0) (v : Phys) :
    fderiv ℝ (compactPrimitive m P η r₂) x v =
      fderiv ℝ P x v * g ‖x‖ + P x * (deriv g ‖x‖ * (inner ℝ v x / ‖x‖)) := by
  have hG : HasFDerivAt (fun y : Phys => g ‖y‖)
      (deriv g ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    ((hg.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_norm_of_ne hx)
  have hfun : compactPrimitive m P η r₂ = fun y => P y * g ‖y‖ := by
    funext y
    simp [compactPrimitive, heq]
  rw [hfun]
  change (fderiv ℝ (P * fun y : Phys => g ‖y‖) x) v = _
  rw [((hP.differentiable (by simp) x).hasFDerivAt.mul hG).fderiv]
  simp [div_eq_inv_mul, mul_comm, mul_left_comm, real_inner_comm]
  ring

private lemma compactPrimitive_second {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₂ : ℝ}
    {g : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    (heq : ∀ r, compactPrimitiveRadial m η r₂ r = g r)
    {x : Phys} (hx : x ≠ 0) (v : Phys) :
    fderiv ℝ (fun y => fderiv ℝ (compactPrimitive m P η r₂) y v) x v =
      fderiv ℝ (fun y => fderiv ℝ P y v) x v * g ‖x‖ +
        2 * fderiv ℝ P x v * (deriv g ‖x‖ * (inner ℝ v x / ‖x‖)) +
        P x * (deriv (deriv g) ‖x‖ * (inner ℝ v x / ‖x‖) ^ 2 +
          deriv g ‖x‖ * (inner ℝ v v / ‖x‖ - (inner ℝ v x) ^ 2 / ‖x‖ ^ 3)) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hG : HasFDerivAt (fun y : Phys => g ‖y‖)
      (deriv g ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    ((hg.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_norm_of_ne hx)
  have hG' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hD : HasFDerivAt (fun y : Phys => deriv g ‖y‖)
      (deriv (deriv g) ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    ((hG'.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_norm_of_ne hx)
  have hI0 : HasFDerivAt (fun y : Phys => inner ℝ v y) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt
  have hN : HasFDerivAt (fun y : Phys => ‖y‖⁻¹) _ x :=
    (hasDerivAt_inv hn).comp_hasFDerivAt x (hasFDerivAt_norm_of_ne hx)
  have hI := hI0.mul hN
  have hPv : ContDiff ℝ ∞ (fun y => fderiv ℝ P y v) :=
    (hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have he : (fun y => fderiv ℝ (compactPrimitive m P η r₂) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ P y v * g ‖y‖ +
        P y * (deriv g ‖y‖ * (inner ℝ v y / ‖y‖)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact compactPrimitive_fderiv hP hg heq hy v
  have H := (((hPv.differentiable (by simp) x).hasFDerivAt.mul hG).add
    ((hP.differentiable (by simp) x).hasFDerivAt.mul (hD.mul hI))).congr_of_eventuallyEq he
  rw [H.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Pi.mul_apply]
  rw [real_inner_comm x v]
  field_simp
  ring

private lemma compactPrimitive_laplacian_of_ne {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₂ : ℝ}
    {g : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hΔ : Δ P = 0)
    (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x) (hg : ContDiff ℝ ∞ g)
    (heq : ∀ r, compactPrimitiveRadial m η r₂ r = g r)
    (hχ : ContDiff ℝ ∞ (compactPrimitive m P η r₂)) {x : Phys} (hx : x ≠ 0) :
    Δ (compactPrimitive m P η r₂) x =
      P x * (deriv (deriv g) ‖x‖ + 2 * deriv g ‖x‖ / ‖x‖) +
        2 * (m : ℝ) * P x * (deriv g ‖x‖ / ‖x‖) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hPsum : ∑ i, fderiv ℝ (fun y => fderiv ℝ P y (eb i)) x (eb i) = 0 := by
    rw [← laplacian_eq_sum_dir hP x, congrFun hΔ x]
    rfl
  have hcross := sum_fderiv_inner hP hhom x
  have hsq := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_right x
  have hself (i : Fin 3) : inner ℝ (eb i) (eb i) = 1 := by simp
  rw [laplacian_eq_sum_dir hχ]
  simp_rw [compactPrimitive_second hP hg heq hx, hself]
  calc
    _ = (∑ i, fderiv ℝ (fun y => fderiv ℝ P y (eb i)) x (eb i)) * g ‖x‖ +
          2 * (deriv g ‖x‖ / ‖x‖) * (∑ i, fderiv ℝ P x (eb i) * inner ℝ (eb i) x) +
          P x * (deriv (deriv g) ‖x‖ * ((∑ i, inner ℝ (eb i) x ^ 2) / ‖x‖ ^ 2) +
            deriv g ‖x‖ * (3 / ‖x‖ - (∑ i, inner ℝ (eb i) x ^ 2) / ‖x‖ ^ 3)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring_nf
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring_nf
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf
      simp only [Finset.sum_mul, Finset.mul_sum]
      ring
    _ = _ := by
      rw [hPsum, hcross, hsq]
      field_simp
      ring

private lemma deriv_radial {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ r : ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) :
    deriv (compactPrimitiveRadial m η r₂) r = -compactPrimitiveWeight m η r :=
  (radial_hasDerivAt hη hs hr₁ r).deriv

private lemma eta_deriv_eq_zero_of_lt {η : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) (ht : t < r₁) : deriv η t = 0 := by
  have he : η =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs'
    exact eta_eq_zero_of_lt hs hs'
  rw [he.deriv_eq]
  simp

/-- **P2.** The Laplacian of the compact primitive is the negative radial
transport defect of its angular test. -/
theorem compactPrimitive_laplacian {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hΔ : Δ P = 0)
    (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) (x : Phys) :
    Δ (compactPrimitive m P η r₂) x =
      -((‖x‖ * deriv η ‖x‖ + ((m : ℝ) + 3) * η ‖x‖) * compactPrimitiveY m P x) := by
  by_cases hx : x = 0
  · subst x
    have he : compactPrimitive m P η r₂ =ᶠ[𝓝 0]
        fun y => compactPrimitiveRadial m η r₂ 0 * P y := by
      filter_upwards [ball_mem_nhds (0 : Phys) hr₁] with y hy
      have hy' : ‖y‖ < r₁ := by simpa using hy
      simp only [compactPrimitive]
      rw [radial_eq_of_lt hη hs hr₁ hy']
      ring
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
    have hl := InnerProductSpace.laplacian_smul
      (f := P) (x := (0 : Phys)) (compactPrimitiveRadial m η r₂ 0)
      (hP.contDiffAt.of_le (by simp))
    simp only [smul_eq_mul] at hl
    change Δ (compactPrimitiveRadial m η r₂ 0 • P) 0 = _
    rw [hl, congrFun hΔ 0]
    have h0 : (0 : ℝ) < r₁ := hr₁
    simp [eta_eq_zero_of_lt hs h0, eta_deriv_eq_zero_of_lt hs h0]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let g := compactPrimitiveRadial m η r₂
    have hg : ContDiff ℝ ∞ g := radial_contDiff hη hs hr₁
    rw [compactPrimitive_laplacian_of_ne hP hΔ hhom hg (fun _ => rfl)
      (compactPrimitive_smooth (m := m) hP hη hs hr₁).1 hx]
    have hder : deriv g ‖x‖ = -compactPrimitiveWeight m η ‖x‖ := deriv_radial hη hs hr₁
    have hd_fun : deriv g = fun r => -compactPrimitiveWeight m η r :=
      funext fun r => deriv_radial hη hs hr₁
    have hder2 : deriv (deriv g) ‖x‖ =
        -((((1 - (m : ℤ) : ℤ) : ℝ) * ‖x‖ ^ (1 - (m : ℤ) - 1) * η ‖x‖ +
          ‖x‖ ^ (1 - (m : ℤ)) * deriv η ‖x‖)) := by
      rw [hd_fun]
      exact (weight_hasDerivAt (m := m) hη hs hr₁ hr).neg.deriv
    rw [hder, hder2]
    simp only [compactPrimitiveWeight, compactPrimitiveY]
    have hz1 : ‖x‖ ^ (1 - (m : ℤ) - 1) = (‖x‖ ^ m)⁻¹ := by
      rw [show 1 - (m : ℤ) - 1 = -(m : ℤ) by ring, zpow_neg, zpow_natCast]
    have hz2 : ‖x‖ ^ (1 - (m : ℤ)) = ‖x‖ / ‖x‖ ^ m := by
      simpa using zpow_sub₀ hn 1 (m : ℤ)
    rw [hz1, hz2]
    field_simp
    push_cast
    ring

private lemma test_fderiv_self {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) (x : Phys) :
    fderiv ℝ (compactPrimitiveTest m P η) x x =
      ‖x‖ * deriv η ‖x‖ * compactPrimitiveY m P x := by
  by_cases hx : x = 0
  · subst x
    have he : compactPrimitiveTest m P η =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : Phys) hr₁] with y hy
      have hy' : ‖y‖ < r₁ := by simpa using hy
      simp [compactPrimitiveTest, eta_eq_zero_of_lt hs hy']
    rw [he.fderiv_eq]
    simp [eta_eq_zero_of_lt hs hr₁]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hN : HasFDerivAt (fun y : Phys => (‖y‖ ^ m)⁻¹) _ x :=
      (hasDerivAt_inv (pow_ne_zero m hn)).comp_hasFDerivAt x
        ((hasFDerivAt_norm_of_ne hx).pow m)
    have hE : HasFDerivAt (fun y : Phys => η ‖y‖)
        (deriv η ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      ((hη.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
        (hasFDerivAt_norm_of_ne hx)
    have H := hE.mul ((hP.differentiable (by simp) x).hasFDerivAt.mul hN)
    have hfun : compactPrimitiveTest m P η =
        fun y => η ‖y‖ * (P y * (‖y‖ ^ m)⁻¹) := by
      funext y
      simp [compactPrimitiveTest, compactPrimitiveY, div_eq_mul_inv]
    rw [hfun]
    change (fderiv ℝ ((fun y : Phys => η ‖y‖) * (P * fun y => (‖y‖ ^ m)⁻¹)) x) x = _
    rw [H.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Pi.mul_apply]
    rw [homogeneous_euler hP hhom x]
    simp only [real_inner_self_eq_norm_sq]
    field_simp
    rcases m with _ | m
    · simp [compactPrimitiveY, mul_comm, mul_left_comm]
    · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_succ]
      unfold compactPrimitiveY
      field_simp
      ring

private lemma test_transport_defect {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hΔ : Δ P = 0)
    (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁) (x : Phys) :
    -((m : ℝ) + 3) * compactPrimitiveTest m P η x -
        fderiv ℝ (compactPrimitiveTest m P η) x x = Δ (compactPrimitive m P η r₂) x := by
  rw [compactPrimitive_laplacian hP hΔ hhom hη hs hr₁, test_fderiv_self hP hhom hη hs hr₁]
  simp only [compactPrimitiveTest]
  ring

/-- The weak Laplacian pairing for a vector-valued field. -/
def WeakLap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F G : Phys → H) : Prop :=
  ∀ Φ : Phys → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    (∫ x, Δ Φ x • F x) = ∫ x, Φ x • G x

/-- The radial moment `r^(-m) ∫ ψ(ξ) • F(rξ) dξ`. -/
def radialMoment {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℕ) (P : Phys → ℝ) (η : ℝ → ℝ) (F : Phys → H) (r : ℝ) : H :=
  (r ^ m)⁻¹ • ∫ x, compactPrimitiveTest m P η x • F (r • x)

private lemma integral_dilate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (q : Phys → ℝ) (F : Phys → H) {r : ℝ} (hr : 0 < r) :
    (∫ x, q x • F (r • x)) = (r ^ 3)⁻¹ • ∫ x, q (r⁻¹ • x) • F x := by
  have h := Measure.integral_comp_smul (volume : Measure Phys)
    (fun x => q (r⁻¹ • x) • F x) r
  simp only [finrank_euclideanSpace_fin, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
    abs_of_pos (inv_pos.mpr (pow_pos hr 3))] at h
  exact h

private lemma radialMoment_eq_dilate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℕ) (P : Phys → ℝ) (η : ℝ → ℝ) (F : Phys → H) {r : ℝ} (hr : 0 < r) :
    radialMoment m P η F r = r ^ (-(m : ℤ) - 3) •
      ∫ x, compactPrimitiveTest m P η (r⁻¹ • x) • F x := by
  rw [radialMoment, integral_dilate _ F hr, smul_smul]
  congr 1
  have h3 : (r ^ 3)⁻¹ = r ^ (-3 : ℤ) := by rw [zpow_neg]; rfl
  rw [← zpow_natCast, h3, ← zpow_neg, ← zpow_add₀ hr.ne']
  congr 1

private lemma laplacian_contDiff {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hD : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 f) := hf.iteratedFDeriv_right (by simp)
  exact ContDiff.sum fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phys) ℝ
      ![stdOrthonormalBasis ℝ Phys i, stdOrthonormalBasis ℝ Phys i]).contDiff.comp hD

private lemma laplacian_hasCompactSupport {f : Phys → ℝ}
    (hc : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine (hc.iteratedFDeriv (𝕜 := ℝ) 2).mono fun x hx => ?_
  contrapose hx
  rw [Function.notMem_support] at hx ⊢
  simp [hx]

private lemma tsupport_laplacian {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    tsupport (Δ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  apply hx
  rw [laplacian_eq_sum_dir hf]
  apply Finset.sum_eq_zero
  intro i _
  have hn1 : x ∉ tsupport (fun y => fderiv ℝ f y (eb i)) :=
    fun h => hn (tsupport_fderiv_apply_subset ℝ (eb i) h)
  rw [fderiv_of_notMem_tsupport ℝ hn1]
  rfl

private lemma compactPrimitive_tsupport {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₂ : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) :
    tsupport (compactPrimitive m P η r₂) ⊆ closedBall (0 : Phys) r₂ := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  apply hx
  have hx' : r₂ < ‖x‖ := by simpa using hn
  simp [compactPrimitive, radial_eq_zero hs hx']

/-- The full rescaled integrand, including its exterior radial power. -/
def radialMomentKernel {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℕ) (P : Phys → ℝ) (η : ℝ → ℝ) (F : Phys → H) (s : ℝ) (x : Phys) : H :=
  s ^ (-(m : ℤ) - 3) • (compactPrimitiveTest m P η (s⁻¹ • x) • F x)

/-- The derivative of `radialMomentKernel` in the radius. -/
def radialMomentRate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℕ) (P : Phys → ℝ) (η : ℝ → ℝ) (r₂ : ℝ) (F : Phys → H) (s : ℝ) (x : Phys) : H :=
  s ^ (-(m : ℤ) - 4) • (Δ (compactPrimitive m P η r₂) (s⁻¹ • x) • F x)

private lemma radialMomentKernel_hasDerivAt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hΔ : Δ P = 0)
    (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    (F : Phys → H) {s : ℝ} (hspos : 0 < s) (x : Phys) :
    HasDerivAt (fun t => radialMomentKernel m P η F t x)
      (radialMomentRate m P η r₂ F s x) s := by
  have hscale : HasDerivAt (fun t : ℝ => t⁻¹ • x) (-(s ^ 2)⁻¹ • x) s := by
    simpa using (hasDerivAt_inv hspos.ne').smul_const x
  have hψ := ((test_contDiff (m := m) hP hη hs hr₁).differentiable (by simp)
    (s⁻¹ • x)).hasFDerivAt.comp_hasDerivAt s hscale
  have hpow := hasDerivAt_zpow (-(m : ℤ) - 3) s (Or.inl hspos.ne')
  have H := hpow.smul (hψ.smul_const (F x))
  apply H.congr_deriv
  have hdir : -(s ^ 2)⁻¹ • x = -s⁻¹ • (s⁻¹ • x) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [hdir, map_smul]
  have hrel := test_transport_defect hP hΔ hhom hη hs hr₁ (s⁻¹ • x)
  have hz : s ^ (-(m : ℤ) - 3) = s * s ^ (-(m : ℤ) - 4) := by
    rw [show -(m : ℤ) - 3 = 1 + (-(m : ℤ) - 4) by ring, zpow_add₀ hspos.ne', zpow_one]
  simp only [radialMomentRate, smul_eq_mul]
  rw [← hrel]
  simp only [smul_add, smul_sub, smul_smul, neg_smul]
  rw [show -(m : ℤ) - 3 - 1 = -(m : ℤ) - 4 by ring, hz]
  simp only [Function.comp_apply]
  have hcan : s * s ^ (-4 - (m : ℤ)) * s⁻¹ = s ^ (-4 - (m : ℤ)) := by
    field_simp
  ring_nf
  rw [hcan]
  push_cast
  module

private lemma radialMomentKernel_integrable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    {F : Phys → H} (hF : LocallyIntegrable F) {s : ℝ} (hspos : 0 < s) :
    Integrable (radialMomentKernel m P η F s) := by
  have hcont : Continuous fun x => compactPrimitiveTest m P η (s⁻¹ • x) :=
    (test_contDiff hP hη hs hr₁).continuous.comp (continuous_const_smul _)
  have hc : HasCompactSupport (fun x => compactPrimitiveTest m P η (s⁻¹ • x)) :=
    (test_hasCompactSupport hs).comp_smul (inv_ne_zero hspos.ne')
  have hi : Integrable (fun x : Phys =>
      s ^ (-(m : ℤ) - 3) • (compactPrimitiveTest m P η (s⁻¹ • x) • F x)) volume :=
    (hF.integrable_smul_left_of_hasCompactSupport hcont hc).smul _
  exact hi

private lemma radialMomentRate_integrable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    {F : Phys → H} (hF : LocallyIntegrable F) {s : ℝ} (hspos : 0 < s) :
    Integrable (radialMomentRate m P η r₂ F s) := by
  have hχ := compactPrimitive_smooth (m := m) hP hη hs hr₁
  have hcont : Continuous fun x => Δ (compactPrimitive m P η r₂) (s⁻¹ • x) :=
    (laplacian_contDiff hχ.1).continuous.comp (continuous_const_smul _)
  have hc : HasCompactSupport (fun x => Δ (compactPrimitive m P η r₂) (s⁻¹ • x)) :=
    (laplacian_hasCompactSupport hχ.2).comp_smul (inv_ne_zero hspos.ne')
  have hi : Integrable (fun x : Phys =>
      s ^ (-(m : ℤ) - 4) • (Δ (compactPrimitive m P η r₂) (s⁻¹ • x) • F x)) volume :=
    (hF.integrable_smul_left_of_hasCompactSupport hcont hc).smul _
  exact hi

private lemma laplacian_comp_smul_real (φ : Phys → ℝ) (hφ : ContDiff ℝ 2 φ) (s : ℝ) :
    Δ (fun x => φ (s • x)) = fun x => s ^ 2 * Δ φ (s • x) := by
  let L : Phys →L[ℝ] Phys := s • ContinuousLinearMap.id ℝ Phys
  have hfun : (fun x => φ (s • x)) = φ ∘ L := rfl
  rw [hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  funext x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.iteratedFDeriv_comp_right hφ x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv : (fun k => L (![stdOrthonormalBasis ℝ Phys i, stdOrthonormalBasis ℝ Phys i] k)) =
      fun k => s • ![stdOrthonormalBasis ℝ Phys i, stdOrthonormalBasis ℝ Phys i] k := rfl
  rw [hv, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

private lemma radialMomentRate_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ r C₀ Cχ : ℝ}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    (F : Phys → H) (hr : 0 < r)
    (hC₀ : ∀ s ∈ Icc (r / 2) (2 * r), ‖s ^ (-(m : ℤ) - 4)‖ ≤ C₀)
    (hCχ : ∀ x, ‖Δ (compactPrimitive m P η r₂) x‖ ≤ Cχ)
    {s : ℝ} (hsI : s ∈ Ioo (r / 2) (2 * r)) (x : Phys) :
    ‖radialMomentRate m P η r₂ F s x‖ ≤
      (closedBall (0 : Phys) (2 * r * r₂)).indicator
        (fun x => C₀ * Cχ * ‖F x‖) x := by
  have hspos : 0 < s := (by linarith [hsI.1] : 0 < s)
  by_cases hx : x ∈ closedBall (0 : Phys) (2 * r * r₂)
  · rw [indicator_of_mem hx]
    have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ r ⟨by linarith, by linarith⟩)
    have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
    simp only [radialMomentRate, norm_smul]
    have hmul : ‖s ^ (-(m : ℤ) - 4)‖ * ‖Δ (compactPrimitive m P η r₂) (s⁻¹ • x)‖ ≤
        C₀ * Cχ := mul_le_mul (hC₀ s ⟨hsI.1.le, hsI.2.le⟩) (hCχ _) (norm_nonneg _) hC₀0
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul (norm_nonneg (F x))
  · rw [indicator_of_notMem hx]
    have hzero : Δ (compactPrimitive m P η r₂) (s⁻¹ • x) = 0 := by
      by_contra hne
      have hy : s⁻¹ • x ∈ closedBall (0 : Phys) r₂ :=
        compactPrimitive_tsupport hs
          (tsupport_laplacian (compactPrimitive_smooth hP hη hs hr₁).1
            (subset_tsupport _ hne))
      have hyN : ‖s⁻¹ • x‖ ≤ r₂ := by simpa using hy
      have hr₂0 : 0 ≤ r₂ := (norm_nonneg _).trans hyN
      apply hx
      rw [mem_closedBall_zero_iff]
      have hnorm : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le)]
      have hxeq : ‖x‖ = s * ‖s⁻¹ • x‖ := by
        rw [hnorm]
        field_simp
      rw [hxeq]
      exact (mul_le_mul_of_nonneg_left hyN hspos.le).trans
        (mul_le_mul_of_nonneg_right hsI.2.le hr₂0)
    simp [radialMomentRate, hzero]

end ThermalCrystals.Ground
