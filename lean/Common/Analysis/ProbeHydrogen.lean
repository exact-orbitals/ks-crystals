module

public import Common.Analysis.ProbeFree

/-! # The hydrogen potential and smooth cutoffs -/

open MeasureTheory Filter Topology Set Real
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace CoulombSystems.ProbeHydrogen

open RealAnalysis.WeakGradient RealAnalysis.H1 CoulombSystems

/-- The Coulomb potential `−1/|x|` (value `0` at the origin). -/
def vH (x : R3) : ℝ := -1 / ‖x‖

theorem integrableOn_ball_norm_rpow {s : ℝ} (hs : -3 < s) (R : ℝ) :
    IntegrableOn (fun x : R3 => ‖x‖ ^ s) (Metric.ball 0 R) vol3 := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Metric.ball_eq_empty.mpr hR]; exact integrableOn_empty
  have h := (integrableOn_fun_norm_addHaar (volume : Measure R3) (f := fun y : ℝ => y ^ s)
    (r := R)).mpr ?_
  · exact h
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have h2 : IntegrableOn (fun y : ℝ => y ^ (s + 2)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
  refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioo
  simp only
  rw [Real.rpow_add hy.1, mul_comm]
  norm_num

theorem measurable_vH : Measurable vH := by
  unfold vH; fun_prop

theorem vH_nonpos (x : R3) : vH x ≤ 0 := by
  unfold vH; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _)

theorem abs_vH (x : R3) : |vH x| = 1 / ‖x‖ := by
  rw [abs_of_nonpos (vH_nonpos x), vH]; ring

/-- The Coulomb potential is in `L^{3/2}` of the unit ball. -/
theorem memLp_vH_inner : MemLp ((Metric.ball (0:R3) 1).indicator vH) (3 / 2) vol3 := by
  rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
  have hm : AEStronglyMeasurable vH (vol3.restrict (Metric.ball 0 1)) :=
    measurable_vH.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  have h := integrableOn_ball_norm_rpow (s := -(3/2)) (by norm_num) 1
  refine h.congr_fun (fun x _ => ?_) measurableSet_ball
  simp only [Real.norm_eq_abs, abs_vH]
  rw [show ((3 / 2 : ℝ≥0∞)).toReal = 3/2 by norm_num, one_div,
    Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

theorem memLp_vH_outer : MemLp ((Metric.ball (0:R3) 1)ᶜ.indicator vH) ∞ vol3 := by
  refine memLp_top_of_bound
    ((measurable_vH.indicator measurableSet_ball.compl).aestronglyMeasurable) 1
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ (Metric.ball (0:R3) 1)ᶜ
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_vH]
    have : 1 ≤ ‖x‖ := by simpa using hx
    rw [div_le_one (by linarith)]; exact this
  · rw [indicator_of_notMem hx]; simp

theorem locallyIntegrable_vH : LocallyIntegrable vH vol3 := by
  have h := (memLp_vH_inner.locallyIntegrable (by rw [ENNReal.le_div_iff_mul_le] <;> norm_num)).add
    (memLp_vH_outer.locallyIntegrable le_top)
  rwa [indicator_self_add_compl] at h

/-- The regularized distance `√(|x|² + ε²)` from the origin. -/
def regDist (ε : ℝ) (x : R3) : ℝ := Real.sqrt (‖x‖ ^ 2 + ε ^ 2)
/-- The `i`-th component of the field `a x / √(|x|² + ε²)`, which regularizes `a x / |x|`. -/
def Fc (a ε : ℝ) (i : Fin 3) (x : R3) : ℝ := a * x i / regDist ε x

theorem regDist_pos {ε : ℝ} (hε : 0 < ε) (x : R3) : 0 < regDist ε x :=
  Real.sqrt_pos.mpr (by positivity)

theorem regDist_sq {ε : ℝ} (x : R3) : regDist ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem hasFDerivAt_regDist {ε : ℝ} (hε : 0 < ε) (x : R3) :
    HasFDerivAt (regDist ε) ((regDist ε x)⁻¹ • innerSL ℝ x) x := by
  have h : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2 + ε ^ 2) ((2 : ℕ) • innerSL ℝ x) x := by
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)
  have hw := (regDist_pos hε x).ne'
  have e : (regDist ε x)⁻¹ • innerSL ℝ x = (1 / (2 * regDist ε x)) • ((2 : ℕ) • innerSL ℝ x) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    field_simp
  rw [e]
  exact h.sqrt (by positivity)

theorem contDiff_regDist {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regDist ε) := by
  unfold regDist
  exact (contDiff_norm_sq ℝ |>.add contDiff_const).sqrt (fun x => by positivity)

theorem contDiff_Fc (a : ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin 3) : ContDiff ℝ ∞ (Fc a ε i) := by
  unfold Fc
  refine (contDiff_const.mul ?_).div (contDiff_regDist hε) (fun x => (regDist_pos hε x).ne')
  exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff

theorem fderiv_Fc (a : ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (x : R3) :
    fderiv ℝ (Fc a ε i) x (EuclideanSpace.single i 1) =
      a * (1 / regDist ε x - x i ^ 2 / regDist ε x ^ 3) := by
  have hp : HasFDerivAt (fun y : R3 => a * y i) (a • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) x :=
    ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt).const_mul a
  have hinv := (hasDerivAt_inv (regDist_pos hε x).ne').comp_hasFDerivAt x (hasFDerivAt_regDist hε x)
  have h := hp.mul hinv
  rw [show Fc a ε i = (fun y : R3 => a * y i) * ((fun y : ℝ => y⁻¹) ∘ regDist ε) from
    funext fun y => by simp [Fc, div_eq_mul_inv], h.fderiv]
  have hw := (regDist_pos hε x).ne'
  simp [EuclideanSpace.inner_single_right]
  field_simp
  ring

theorem integrable_cont_mul_cs {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable (fun x => f x * g x) vol3 :=
  (hf.mul hg).integrable_of_hasCompactSupport (hgs.mul_left (f := f))

theorem fderiv_sq_apply {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (x v : R3) :
    fderiv ℝ (fun y => ζ y ^ 2) x v = 2 * ζ x * fderiv ℝ ζ x v := by
  have h := ((hζ.differentiable (by simp)) x).hasFDerivAt.pow 2
  rw [h.fderiv]; simp

theorem norm_gradient_sq (ζ : R3 → ℝ) (x : R3) :
    ‖gradient ζ x‖ ^ 2 = ∑ i, (fderiv ℝ ζ x (EuclideanSpace.single i 1)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

theorem sum_sq_coord (x : R3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

theorem continuous_regDist {ε : ℝ} (hε : 0 < ε) : Continuous (regDist ε) := (contDiff_regDist hε).continuous

theorem ibp_Fc (a : ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin 3) {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hcs : HasCompactSupport ζ) :
    ∫ x, Fc a ε i x * fderiv ℝ (fun y => ζ y ^ 2) x (EuclideanSpace.single i 1) =
      - ∫ x, fderiv ℝ (Fc a ε i) x (EuclideanSpace.single i 1) * ζ x ^ 2 := by
  have hF := contDiff_Fc a hε i
  have hζ2 : ContDiff ℝ ∞ (fun y => ζ y ^ 2) := hζ.pow 2
  have hcs2 : HasCompactSupport (fun y => ζ y ^ 2) := (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num) : HasCompactSupport fun y => ζ y ^ 2)
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact integrable_cont_mul_cs (continuous_fderiv_apply hF _) hζ2.continuous hcs2
  · exact integrable_cont_mul_cs hF.continuous (continuous_fderiv_apply hζ2 _)
      (hcs2.fderiv_apply ℝ _)
  · exact integrable_cont_mul_cs hF.continuous hζ2.continuous hcs2
  · exact fun x _ => (hF.differentiable (by simp)) x
  · exact fun x _ => (hζ2.differentiable (by simp)) x

theorem key_ineq_eps {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hcs : HasCompactSupport ζ) :
    2 * a * ∫ x, ζ x ^ 2 / regDist ε x ≤ (∫ x, ‖gradient ζ x‖ ^ 2) + a ^ 2 * ∫ x, ζ x ^ 2 := by
  set e : Fin 3 → R3 := fun i => EuclideanSpace.single i 1 with he
  have hcs2 : HasCompactSupport (fun y => ζ y ^ 2) := (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num) : HasCompactSupport fun y => ζ y ^ 2)
  have hwc := continuous_regDist hε
  have hw0 : ∀ x, regDist ε x ≠ 0 := fun x => (regDist_pos hε x).ne'
  set D : R3 → ℝ := fun x => a * (3 / regDist ε x - ‖x‖ ^ 2 / regDist ε x ^ 3) with hD
  have hDc : Continuous D := by
    simp only [hD]
    exact continuous_const.mul ((continuous_const.div hwc hw0).sub
      ((continuous_norm.pow 2).div (hwc.pow 3) fun x => pow_ne_zero 3 (hw0 x)))
  have hDsum : ∀ x, ∑ i, fderiv ℝ (Fc a ε i) x (e i) = D x := by
    intro x
    simp only [he, fderiv_Fc a hε, hD, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_div, sum_sq_coord]
    simp [Finset.sum_const]
  have hdiv : ∀ x, 2 * a * (ζ x ^ 2 / regDist ε x) ≤ D x * ζ x ^ 2 := by
    intro x
    have hwp := regDist_pos hε x
    have hsq := regDist_sq (ε := ε) x
    have : 2 / regDist ε x ≤ 3 / regDist ε x - ‖x‖ ^ 2 / regDist ε x ^ 3 := by
      rw [show ‖x‖ ^ 2 = regDist ε x ^ 2 - ε ^ 2 by linarith]
      rw [div_sub_div _ _ hwp.ne' (pow_ne_zero 3 hwp.ne'), div_le_div_iff₀ hwp (by positivity)]
      nlinarith [sq_nonneg ε, pow_pos hwp 4, sq_nonneg (regDist ε x)]
    have h2 : 0 ≤ ζ x ^ 2 := sq_nonneg _
    calc 2 * a * (ζ x ^ 2 / regDist ε x) = a * (2 / regDist ε x) * ζ x ^ 2 := by ring
      _ ≤ a * (3 / regDist ε x - ‖x‖ ^ 2 / regDist ε x ^ 3) * ζ x ^ 2 := by gcongr
  have hpt : ∀ x, -(∑ i, Fc a ε i x * fderiv ℝ (fun y => ζ y ^ 2) x (e i)) ≤
      ‖gradient ζ x‖ ^ 2 + a ^ 2 * ζ x ^ 2 := by
    intro x
    have hwp := regDist_pos hε x
    have hF2 : ∑ i, Fc a ε i x ^ 2 ≤ a ^ 2 := by
      simp only [Fc, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, sum_sq_coord]
      rw [div_le_iff₀ (by positivity), regDist_sq]
      nlinarith [sq_nonneg a, sq_nonneg ε]
    rw [norm_gradient_sq]
    simp only [he, fderiv_sq_apply hζ] at hF2 ⊢
    simp only [Fin.sum_univ_three] at hF2 ⊢
    nlinarith [sq_nonneg (fderiv ℝ ζ x (EuclideanSpace.single 0 1) + ζ x * Fc a ε 0 x),
      sq_nonneg (fderiv ℝ ζ x (EuclideanSpace.single 1 1) + ζ x * Fc a ε 1 x),
      sq_nonneg (fderiv ℝ ζ x (EuclideanSpace.single 2 1) + ζ x * Fc a ε 2 x),
      mul_le_mul_of_nonneg_left hF2 (sq_nonneg (ζ x))]
  -- integrability
  have hI1 : Integrable (fun x => 2 * a * (ζ x ^ 2 / regDist ε x)) vol3 := by
    have := integrable_cont_mul_cs (continuous_const.div hwc hw0) (hζ.continuous.pow 2) hcs2
      (f := fun x => 2 * a / regDist ε x)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.pow_apply]; ring
  have hI2 : Integrable (fun x => D x * ζ x ^ 2) vol3 :=
    integrable_cont_mul_cs hDc (hζ.continuous.pow 2) hcs2
  have hIi : ∀ i, Integrable (fun x => Fc a ε i x * fderiv ℝ (fun y => ζ y ^ 2) x (e i)) vol3 :=
    fun i => integrable_cont_mul_cs (contDiff_Fc a hε i).continuous
      (continuous_fderiv_apply (hζ.pow 2) _) (hcs2.fderiv_apply ℝ _)
  have hI3 : Integrable (fun x => -(∑ i, Fc a ε i x * fderiv ℝ (fun y => ζ y ^ 2) x (e i)))
      vol3 := (integrable_finsetSum _ fun i _ => hIi i).neg
  have hG : Integrable (fun x => ‖gradient ζ x‖ ^ 2) vol3 := by
    have hgc : Continuous (gradient ζ) :=
      (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hζ.continuous_fderiv (by simp))
    have hgcs : HasCompactSupport (gradient ζ) :=
      (hcs.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)
    exact (hgc.norm.pow 2).integrable_of_hasCompactSupport ((hgcs.norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num) : HasCompactSupport fun x => ‖gradient ζ x‖ ^ 2))
  have hZ : Integrable (fun x => ζ x ^ 2) vol3 :=
    (hζ.continuous.pow 2).integrable_of_hasCompactSupport hcs2
  have hI4 : Integrable (fun x => ‖gradient ζ x‖ ^ 2 + a ^ 2 * ζ x ^ 2) vol3 :=
    hG.add (hZ.const_mul _)
  have hibp : ∫ x, D x * ζ x ^ 2 =
      ∫ x, -(∑ i, Fc a ε i x * fderiv ℝ (fun y => ζ y ^ 2) x (e i)) := by
    rw [integral_neg, integral_finsetSum _ fun i _ => hIi i]
    simp only [he, ibp_Fc a hε _ hζ hcs, Finset.sum_neg_distrib, neg_neg]
    rw [← integral_finsetSum (f := fun i x => fderiv ℝ (Fc a ε i) x (EuclideanSpace.single i 1) *
      ζ x ^ 2) _ fun i _ => integrable_cont_mul_cs
      (continuous_fderiv_apply (contDiff_Fc a hε i) _) (hζ.continuous.pow 2) hcs2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Finset.sum_mul]
    rw [← hDsum x]
  calc 2 * a * ∫ x, ζ x ^ 2 / regDist ε x = ∫ x, 2 * a * (ζ x ^ 2 / regDist ε x) := by
        rw [integral_const_mul]
    _ ≤ ∫ x, D x * ζ x ^ 2 := integral_mono hI1 hI2 hdiv
    _ = _ := hibp
    _ ≤ ∫ x, ‖gradient ζ x‖ ^ 2 + a ^ 2 * ζ x ^ 2 := integral_mono hI3 hI4 hpt
    _ = _ := by rw [integral_add hG (hZ.const_mul _), integral_const_mul]

theorem integrable_sq_div_norm {ζ : R3 → ℝ} (hζ : Continuous ζ) (hcs : HasCompactSupport ζ) :
    Integrable (fun x => ζ x ^ 2 / ‖x‖) vol3 := by
  have hcs2 : HasCompactSupport fun y => ζ y ^ 2 :=
    hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have h := (locallyIntegrable_vH.neg).integrable_smul_left_of_hasCompactSupport
    (hζ.pow 2) hcs2
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [vH, smul_eq_mul]; ring

/-- Ground-state substitution with weight `e^{-a|x|}`:
`2a ∫ ζ²/|x| ≤ ∫ |∇ζ|² + a² ∫ ζ²` for smooth compactly supported `ζ` and `a ≥ 0`. -/
theorem hardy_coulomb {a : ℝ} (ha : 0 ≤ a) {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hcs : HasCompactSupport ζ) :
    2 * a * ∫ x, ζ x ^ 2 / ‖x‖ ≤ (∫ x, ‖gradient ζ x‖ ^ 2) + a ^ 2 * ∫ x, ζ x ^ 2 := by
  have hε : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  have hlim : Tendsto (fun k : ℕ => ∫ x, ζ x ^ 2 / regDist (1 / ((k:ℝ) + 1)) x) atTop
      (𝓝 (∫ x, ζ x ^ 2 / ‖x‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ζ x ^ 2 / ‖x‖) ?_
      (integrable_sq_div_norm hζ.continuous hcs) ?_ ?_
    · intro k
      exact ((hζ.continuous.pow 2).div (continuous_regDist (hε k))
        fun x => (regDist_pos (hε k) x).ne').aestronglyMeasurable
    · intro k
      filter_upwards [measure_singleton (μ := vol3) (0:R3) |> compl_mem_ae_iff.mpr] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hw : ‖x‖ ≤ regDist (1 / ((k:ℝ) + 1)) x :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 / ((k:ℝ) + 1))])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (regDist_pos (hε k) x).le)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hx0 hw
    · filter_upwards [measure_singleton (μ := vol3) (0:R3) |> compl_mem_ae_iff.mpr] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.div ?_ hx0.ne'
      have h1 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ((h1.pow 2).const_add (‖x‖ ^ 2)).sqrt
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq (norm_nonneg x)] at h2
      exact h2
  refine le_of_tendsto' (hlim.const_mul (2 * a)) fun k => ?_
  exact key_ineq_eps ha (hε k) hζ hcs

theorem integrable_norm_gradient_sq {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hcs : HasCompactSupport ζ) : Integrable (fun x => ‖gradient ζ x‖ ^ 2) vol3 := by
  have hgc : Continuous (gradient ζ) :=
    (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hζ.continuous_fderiv (by simp))
  have hgcs : HasCompactSupport (gradient ζ) :=
    (hcs.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)
  exact (hgc.norm.pow 2).integrable_of_hasCompactSupport
    (hgcs.norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num) :
      HasCompactSupport fun x => ‖gradient ζ x‖ ^ 2)

section Approx

open CoulombSystems.ProbeFree

lemma norm_gradient_eq (f : R3 → ℝ) (x : R3) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

/-- A fixed smooth cutoff, `1` on the unit ball and supported in the ball of radius `2`. -/
def bump1 : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at scale `k + 1`. -/
def chiK (k : ℕ) (x : R3) : ℝ := bump1 (((k:ℝ) + 1)⁻¹ • x)

lemma sK_pos (k : ℕ) : (0:ℝ) < ((k:ℝ) + 1)⁻¹ := by positivity

lemma sK_le_one (k : ℕ) : ((k:ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])

lemma contDiff_chiK (k : ℕ) : ContDiff ℝ ∞ (chiK k) :=
  bump1.contDiff.comp (contDiff_id.const_smul _)

lemma hasCompactSupport_chiK (k : ℕ) : HasCompactSupport (chiK k) :=
  bump1.hasCompactSupport.comp_smul (sK_pos k).ne'

lemma chiK_nonneg (k : ℕ) (x : R3) : 0 ≤ chiK k x := bump1.nonneg

lemma chiK_le_one (k : ℕ) (x : R3) : chiK k x ≤ 1 := bump1.le_one

lemma chiK_eq_one {k : ℕ} {x : R3} (hx : ‖x‖ ≤ (k:ℝ) + 1) : chiK k x = 1 := by
  refine bump1.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sK_pos k)]
  show ((k:ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

lemma exists_bound_fderiv_chiK : ∃ C, 0 ≤ C ∧ ∀ k x, ‖fderiv ℝ (chiK k) x‖ ≤ C := by
  have hc : Continuous (fderiv ℝ (bump1 : R3 → ℝ)) :=
    (bump1.contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (bump1.hasCompactSupport.fderiv ℝ)
  refine ⟨max C 0, le_max_right _ _, fun k x => ?_⟩
  set s : ℝ := ((k:ℝ) + 1)⁻¹
  have hd : HasFDerivAt (chiK k)
      ((fderiv ℝ (bump1 : R3 → ℝ) (s • x)).comp (s • ContinuousLinearMap.id ℝ R3)) x := by
    have h1 : HasFDerivAt (fun y : R3 => s • y) (s • ContinuousLinearMap.id ℝ R3) x :=
      (hasFDerivAt_id x).const_smul s
    exact (((bump1.contDiff (n := 1)).differentiable (by simp)) (s • x)).hasFDerivAt.comp x h1
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 : ‖s • ContinuousLinearMap.id ℝ R3‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (sK_pos k), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (sK_le_one k)
  calc ‖fderiv ℝ (bump1 : R3 → ℝ) (s • x)‖ * ‖s • ContinuousLinearMap.id ℝ R3‖
      ≤ max C 0 * 1 := mul_le_mul ((hC _).trans (le_max_left _ _)) h2 (norm_nonneg _)
        (le_max_right _ _)
    _ = max C 0 := mul_one _

end Approx

end CoulombSystems.ProbeHydrogen

