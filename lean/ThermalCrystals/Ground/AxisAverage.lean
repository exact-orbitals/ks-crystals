module

public import ThermalCrystals.Ground.AxisSource

/-! # Averages over the axis in the form space

`axisAverage ζ ψ form = ∫ ψ(y) e^(-ζ‖y‖) form(0, y) dy` averages the values on the axis of a lifted
mode in the form space. The equation on the axis bounds its form pairing with a test `Θ` by the norm
of `Θ` in the column space (`exists_axisAverage_bound`). With a multiplier `N` this bounds `N v` for
the average `v`, in the norm of the form, by the size of the traces in the column space
(`norm_multiplier_average_sq_le`): the traces of low degree therefore vanish also in the form space.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground

attribute [local instance] InnerProductSpace.complexToReal

/-- Coordinate formula for the Euclidean Laplacian. -/
theorem coordinateLaplacian_eq {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    coordinateLaplacian φ = Laplacian.laplacian φ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  funext x
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  funext k
  fin_cases k <;> simp

/-- The average over the axis with the weight `ψ e^(-ζ‖y‖)`. -/
def axisAverage {d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ζ : ℝ) (ψ : Phys → ℝ)
    (form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F) : F :=
  ∫ y, (((ψ y * Real.exp (-ζ * ‖y‖) : ℝ)) : ℂ) • mixedPointValue form 0 y

section Average

variable {d : ℕ} {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F} {ζ : ℝ}
  {ψ : Phys → ℝ}

theorem integrable_axisAverage (hf : IsMixedSobolevJet (d + 3) 2 form) (hψ : Continuous ψ)
    (cψ : HasCompactSupport ψ) : Integrable fun y =>
      (((ψ y * Real.exp (-ζ * ‖y‖) : ℝ)) : ℂ) • mixedPointValue form 0 y := by
  have value : Continuous fun y : Phys => mixedPointValue form (0 : MixedSobolev.PartialWaveSpace d) y :=
    (mixedPointValue_continuous_ae (by omega) (by norm_num) hf 0).1
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact cψ.mono fun y hy h => hy (by simp [h])

theorem inner_axisAverage (hf : IsMixedSobolevJet (d + 3) 2 form) (hψ : Continuous ψ)
    (cψ : HasCompactSupport ψ) (Θ : F) : inner ℂ Θ (axisAverage ζ ψ form) =
      ∫ y, ψ y • (((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) * inner ℂ Θ (mixedPointValue form 0 y)) := by
  rw [axisAverage, ← integral_inner (integrable_axisAverage hf hψ cψ)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_smul_right, Complex.ofReal_mul, Complex.real_smul]
  ring

/-- The average of a mode in the column space is small when its trace is small. -/
theorem norm_axisAverage_le {ε r : ℝ} (supp : tsupport ψ ⊆ ball 0 r)
    (hψ : Continuous ψ) (cψ : HasCompactSupport ψ)
    (small : ∀ y ∈ ball (0 : Phys) r, ‖mixedPointValue form 0 y‖ ≤ ε) :
    ‖axisAverage ζ ψ form‖ ≤ (∫ y, |ψ y| * Real.exp (|ζ| * r)) * ε := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (((hψ.abs.integrable_of_hasCompactSupport
    cψ.abs).mul_const _).mul_const _) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball (0 : Phys) r
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _))
      (small y hy) (norm_nonneg _) (by positivity)
    exact mul_le_mul ((neg_le_abs ζ)) (mem_ball_zero_iff.mp hy).le (norm_nonneg _) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport fun h => hy (supp h)]
    simp

end Average

/-- **The equation on the axis bounds the average in the form space.** -/
theorem exists_axisAverage_bound (d : ℕ) {ζ μ shift r B W : ℝ} (hB : 0 ≤ B)
    (hW : 0 ≤ W) {ψ : Phys → ℝ} (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ)
    (supp : tsupport ψ ⊆ ball 0 r) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : F →L[ℂ] H}
      {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
      {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F},
      IsMixedSobolevJet (d + 4) 2 mode → mixedJetNormSq mode (d + 4) 2 ≤ B ^ 2 →
      IsMixedSobolevJet (d + 2) 2 source → mixedJetNormSq source (d + 2) 2 ≤ B ^ 2 →
      IsMixedSobolevJet (d + 3) 2 form →
      (∀ y, I (mixedPointValue form 0 y) = mixedPointValue mode 0 y) →
      ∀ {Θ : F} {w : Phys → H} {pair : Phys → H → ℂ}, HalfHolderOn r (W * ‖I Θ‖) w →
      (∀ y ∈ ball (0 : Phys) r, ∀ v : F,
        pair y (I v) = inner ℂ Θ v + inner ℂ (w y) (I v) - shift * inner ℂ (I Θ) (I v)) →
      ∫ y, (-(1 / 2 : ℝ) * coordinateLaplacian ψ y - ζ / ‖y‖ * ψ y) •
          inner ℂ (I Θ) (Real.exp (-ζ * ‖y‖) • traceJet mode [] [] (0, y)) =
        ∫ y, ψ y • (inner ℂ (I Θ) (Real.exp (-ζ * ‖y‖) • traceForcing μ mode source (0, y)) -
          pair y (Real.exp (-ζ * ‖y‖) • traceJet mode [] [] (0, y))) →
      ‖inner ℂ Θ (axisAverage ζ ψ form)‖ ≤ K * ‖I Θ‖ := by
  obtain ⟨C, hC, holder⟩ := exists_axisSource_halfHolder d (ζ := ζ) (μ := μ) (shift := shift)
    hB hW
  obtain ⟨C', hC', value⟩ := exists_pointValue_halfHolder (n := 2 * d + 3) (d + 2) (by omega)
  set L : Phys → ℝ := fun y => -(1 / 2 : ℝ) * coordinateLaplacian ψ y - ζ / ‖y‖ * ψ y with hL
  have intL : Integrable L := by
    have h := (coulombCusp_integrable_coulombTest (R := r) (ζ := ζ) (M := 1) hψ cψ supp
      (f := fun _ => 1) aestronglyMeasurable_const (by simp)).re
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [hL, coordinateLaplacian_eq, Complex.real_smul, mul_one]
    exact Complex.ofReal_re _
  have intψ : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport cψ
  have offL {y : Phys} (hy : y ∉ ball (0 : Phys) r) : L y = 0 := by
    have h : y ∉ tsupport ψ := fun h => hy (supp h)
    simp only [hL, coordinateLaplacian_eq, coulombCusp_laplacian_eq_zero_of_notMem_tsupport h,
      image_eq_zero_of_notMem_tsupport h, mul_zero, sub_zero]
  set e := Real.exp (|ζ| * r)
  refine ⟨(∫ y, |ψ y|) * C + (∫ y, |L y|) * (e * (C' * B)), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ I mode source form hm mode_le hs source_le hf image Θ w pair hw read eq
  have key := axis_equation_pointValue hm hs image read supp eq
  have hp := holder hm mode_le hs source_le le_rfl hw
  have hU : HalfHolderOn r (C' * B) (mixedPointValue mode 0) := by
    have := value hB hm mode_le [] (by simp) 0 r
    simpa only [List.append_nil] using this
  have left : ‖∫ y, L y • (((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) *
      inner ℂ (I Θ) (mixedPointValue mode 0 y))‖ ≤ (∫ y, |L y|) * (e * (C' * B) * ‖I Θ‖) := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (intL.abs.mul_const _) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Phys) r
    · rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (norm_nonneg _)
        (Real.exp_nonneg _)) (abs_nonneg _)
      · exact mul_le_mul (neg_le_abs ζ) (mem_ball_zero_iff.mp hy).le (norm_nonneg _) (abs_nonneg _)
      · exact (norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hU.1 y hy) (norm_nonneg _)).trans_eq (mul_comm _ _))
    · simp [offL hy]
  have intp : Integrable fun y => ψ y • axisSource mode source ζ μ shift (I Θ) w y := by
    refine (integrableOn_iff_integrable_of_support_subset (s := ball (0 : Phys) r) ?_).mp ?_
    · intro y hy
      by_contra h
      exact hy (by simp [image_eq_zero_of_notMem_tsupport fun h' => h (supp h')])
    · refine (intψ.norm.mul_const (C * ‖I Θ‖)).integrableOn.mono' ?_ ?_
      · exact hψ.continuous.aestronglyMeasurable.restrict.smul
          (hp.continuousOn.aestronglyMeasurable measurableSet_ball)
      · refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun y hy => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hp.1 y hy) (norm_nonneg _)
  have right : ‖∫ y, ψ y • axisSource mode source ζ μ shift (I Θ) w y‖ ≤
      (∫ y, |ψ y|) * (C * ‖I Θ‖) := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (intψ.abs.mul_const _) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Phys) r
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hp.1 y hy) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport fun h => hy (supp h)]
  have intq : Integrable fun y => ψ y • (((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) *
      inner ℂ Θ (mixedPointValue form 0 y)) := by
    refine ((integrable_axisAverage (ζ := ζ) hf hψ.continuous cψ).const_inner Θ).congr
      (Eventually.of_forall fun y => ?_)
    simp only [inner_smul_right, Complex.ofReal_mul, Complex.real_smul]
    ring
  simp only [smul_sub] at key
  rw [integral_sub intp intq, ← inner_axisAverage hf hψ.continuous cψ] at key
  have : inner ℂ Θ (axisAverage ζ ψ form) =
      (∫ y, ψ y • axisSource mode source ζ μ shift (I Θ) w y) -
        ∫ y, L y • (((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) * inner ℂ (I Θ) (mixedPointValue mode 0 y)) := by
    rw [key]
    ring
  rw [this]
  refine (norm_sub_le _ _).trans ((add_le_add right left).trans_eq ?_)
  ring

/-- **The averages vanish in the form space where `N` is the identity.** The multiplier `N`
satisfies the bounds of `GroundCell.exists_formMultiplier`; `N (N v)` is an admissible test. -/
theorem norm_multiplier_average_sq_le {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {I : F →L[ℂ] H} {N : F → F} {v : F}
    {K L ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (energy : ‖N v‖ ^ 2 ≤
      (inner ℂ v (N (N v))).re + L / 2 * ‖I v‖ ^ 2)
    (range : ‖I (N (N v))‖ ≤ ‖I v‖) (test : ‖inner ℂ (N (N v)) v‖ ≤ K * ‖I (N (N v))‖)
    (small : ‖I v‖ ≤ ε) : ‖N v‖ ^ 2 ≤ K * ε + L / 2 * ε ^ 2 := by
  have h : (inner ℂ v (N (N v))).re ≤ K * ε := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_inner_symm]
    exact test.trans (mul_le_mul_of_nonneg_left (range.trans small) hK)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2)
    (by positivity : 0 ≤ L / 2)
  linarith

/-- A locally uniform limit of form pairings on the axis is zero when all averages of the forms
tend to zero against the tests. -/
theorem axis_limit_eq_zero {d : ℕ} {F : ℕ → Type} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)] [∀ n, CompleteSpace (F n)]
    {form : ∀ n, List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F n}
    (hf : ∀ n, IsMixedSobolevJet (d + 3) 2 (form n)) {ζ r : ℝ} (θ : ∀ n, F n)
    {f : MixedSobolev.PartialWaveSpace d × Phys → ℂ} (cf : Continuous f)
    (limit : TendstoLocallyUniformly
      (fun n z => inner ℂ (θ n) (mixedPointValue (form n) z.1 z.2)) f atTop)
    (average : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 r →
      Tendsto (fun n => inner ℂ (θ n) (axisAverage ζ ψ (form n))) atTop (𝓝 0)) :
    ∀ y ∈ ball (0 : Phys) r, f (0, y) = 0 := by
  set h : Phys → ℂ := fun y => ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) * f (0, y) with hh
  have ch : Continuous h := by fun_prop
  have zero : ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball (0 : Phys) r → h y = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (ch.locallyIntegrable.locallyIntegrableOn _) fun ψ hψ cψ supp => ?_
    refine tendsto_nhds_unique (f := fun n => inner ℂ (θ n) (axisAverage ζ ψ (form n)))
      (l := atTop) ?_ (average ψ hψ cψ supp)
    simp_rw [inner_axisAverage (hf _) hψ.continuous cψ]
    have unif : TendstoUniformlyOn
        (fun n (y : Phys) => inner ℂ (θ n) (mixedPointValue (form n) (0 : MixedSobolev.PartialWaveSpace d) y))
        (fun y => f (0, y)) atTop (tsupport ψ) := by
      have := (tendstoLocallyUniformly_iff_forall_isCompact.mp limit
        ((fun y : Phys => ((0 : MixedSobolev.PartialWaveSpace d), y)) '' tsupport ψ)
        (cψ.isCompact.image (by fun_prop))).comp fun y : Phys => ((0 : MixedSobolev.PartialWaveSpace d), y)
      exact this.mono (subset_preimage_image _ _)
    have value (n : ℕ) : Continuous fun y : Phys =>
        inner ℂ (θ n) (mixedPointValue (form n) (0 : MixedSobolev.PartialWaveSpace d) y) :=
      continuous_const.inner (mixedPointValue_continuous_ae (by omega) (by norm_num) (hf n) 0).1
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => |ψ y| * (Real.exp (-ζ * ‖y‖) * (‖f (0, y)‖ + 1))) (Eventually.of_forall fun n =>
        (hψ.continuous.smul ((by fun_prop : Continuous fun y : Phys =>
          ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)).mul (value n))).aestronglyMeasurable) ?_
      ((by fun_prop : Continuous fun y : Phys => |ψ y| * (Real.exp (-ζ * ‖y‖) *
        (‖f (0, y)‖ + 1))).integrable_of_hasCompactSupport (cψ.abs.mul_right)) ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif 1 one_pos] with n hn
      refine Eventually.of_forall fun y => ?_
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      by_cases hy : y ∈ tsupport ψ
      · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
          (abs_nonneg _)
        have near := hn y hy
        rw [dist_comm, dist_eq_norm] at near
        have := norm_sub_norm_le (inner ℂ (θ n) (mixedPointValue (form n) 0 y)) (f (0, y))
        linarith
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ tsupport ψ
      · exact ((unif.tendsto_at hy).const_mul _).const_smul _
      · simp [image_eq_zero_of_notMem_tsupport hy]
  intro y hy
  have dense : (ball (0 : Phys) r) ⊆ closure {y | h y = 0} := by
    intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ ball (0 : Phys) r ∩ ball y ε, h x = 0 := by
      by_contra! none
      have null : volume (ball (0 : Phys) r ∩ ball y ε) = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp zero)
        exact fun x hx h' => none x hx (h' hx.1)
      exact ((isOpen_ball.inter isOpen_ball).measure_pos _ ⟨y, hy, mem_ball_self hε⟩).ne' null
    exact ⟨x, hx', by simpa [dist_comm] using hx.2⟩
  have : h y = 0 := (isClosed_eq ch continuous_const).closure_subset (dense hy)
  exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (Real.exp_pos _).ne')

end ThermalCrystals.Ground
