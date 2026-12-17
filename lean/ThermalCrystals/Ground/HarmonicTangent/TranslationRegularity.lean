import ThermalCrystals.Ground.HarmonicTangent.TangentAlgebra

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set Asymptotics InnerProductSpace
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

lemma test_taylor_remainder {φ : Space → ℂ} (hφ : IsTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : Space,
      ‖φ (x - v) - φ x + fderiv ℝ φ x v‖ ≤ C * ‖v‖ ^ 2 := by
  have hφ_infty : ContDiff ℝ ∞ φ := hφ.1.of_le (by simp)
  obtain ⟨C, hC, hbound⟩ := hφ.2.exists_bound_iteratedFDeriv hφ_infty 2
  refine ⟨C, hC, fun x v => ?_⟩
  let g : ℝ → ℂ := fun t => φ (x + t • (-v))
  have hg : ContDiff ℝ ∞ g := hφ_infty.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hderiv (t : ℝ) : iteratedDeriv 2 g t =
      iteratedFDeriv ℝ 2 φ (x + t • (-v)) (fun _ => -v) := by
    have hr := HarmonicGrowth.iteratedDeriv_ray
      (f := fun z => φ (x + z)) (hφ_infty.comp (contDiff_const.add contDiff_id)) (-v) 2 t
    change iteratedDeriv 2 g t = _ at hr
    rw [iteratedFDeriv_comp_add_left] at hr
    exact hr
  have hsec (t : ℝ) : ‖iteratedDeriv 2 g t‖ ≤ C * ‖v‖ ^ 2 := by
    rw [hderiv]
    calc
      ‖iteratedFDeriv ℝ 2 φ (x + t • (-v)) (fun _ => -v)‖ ≤
          ‖iteratedFDeriv ℝ 2 φ (x + t • (-v))‖ * ∏ _ : Fin 2, ‖-v‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ C * ‖v‖ ^ 2 := by
        have h := hbound 2 (by norm_num) (x + t • (-v))
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_neg]
        nlinarith
  have htaylor := taylor_mean_remainder_bound (a := 0) (b := 1) (x := 1) (n := 1)
    (C := C * ‖v‖ ^ 2) (hg.of_le (by norm_num)).contDiffOn (by norm_num) (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1))
        (hg.of_le (by simp)).contDiffAt hy]
      exact hsec y)
  have ht0 (k : ℕ) : iteratedDerivWithin k g (Icc 0 1) 0 = iteratedDeriv k g 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1))
      (hg.of_le (by simp)).contDiffAt (by norm_num)]
  rw [taylor_within_apply] at htaylor
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul, sub_zero, zero_pow, one_pow, Nat.factorial_one] at htaylor
  rw [ht0 0, ht0 1] at htaylor
  have hd1 : iteratedDeriv 1 g 0 = -fderiv ℝ φ x v := by
    rw [iteratedDeriv_one]
    have hline : HasDerivAt (fun t : ℝ => x + t • (-v)) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x
    have hd := (hφ_infty.differentiable (by simp) (x + (0 : ℝ) • (-v))).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa [g, Function.comp_def, neg_smul] using hd.deriv
  simp only [zero_smul, iteratedDeriv_zero, zero_add, add_zero, one_smul] at htaylor
  rw [hd1] at htaylor
  have heq : φ (x - v) - φ x + fderiv ℝ φ x v =
      φ (x - v) - (φ x + -fderiv ℝ φ x v) := by ring
  rw [heq]
  simpa [g, sub_eq_add_neg] using htaylor

def testRemainder (φ : Space → ℂ) (v x : Space) : ℂ :=
  φ (x - v) - φ x + fderiv ℝ φ x v

lemma testRemainder_isTest {φ : Space → ℂ} (hφ : IsTest φ) (v : Space) :
    IsTest (testRemainder φ v) := by
  have hd : IsTest (fun x => fderiv ℝ φ x v) :=
    ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hφ.2.fderiv_apply ℝ v⟩
  exact ((testTranslate_isTest hφ v).sub hφ).add hd

lemma testDirectional_isTest {φ : Space → ℂ} (hφ : IsTest φ) (v : Space) :
    IsTest (fun x => fderiv ℝ φ x v) :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hφ.2.fderiv_apply ℝ v⟩

lemma testRemainder_support {φ : Space → ℂ} {R : ℝ}
    (hR : tsupport φ ⊆ Metric.closedBall 0 R) {v : Space} (hv : ‖v‖ ≤ 1) :
    tsupport (testRemainder φ v) ⊆ Metric.closedBall 0 (max R 0 + 1) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hxB
  have hxnorm : max R 0 + 1 < ‖x‖ := by simpa using hxB
  have hxφ : x ∉ tsupport φ := by
    intro hxt
    have hn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxt
    have hle : R ≤ max R 0 := le_max_left _ _
    linarith [norm_nonneg x]
  have hxvφ : x - v ∉ tsupport φ := by
    intro hxt
    have hn : ‖x - v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxt
    have htri := norm_sub_norm_le x v
    have hmax : R ≤ max R 0 := le_max_left _ _
    linarith
  have hfd : fderiv ℝ φ x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxt
    exact hxφ (tsupport_fderiv_subset ℝ hxt)
  exact hx (by simp [testRemainder, image_eq_zero_of_notMem_tsupport hxvφ,
    image_eq_zero_of_notMem_tsupport hxφ, hfd])

lemma test_remainder_isLittleO {φ : Space → ℂ} (hφ : IsTest φ) :
    (fun v => (eLpNorm (testRemainder φ v) 2 volume).toReal) =o[𝓝 0] (fun v => v) := by
  obtain ⟨C, hC, hrem⟩ := test_taylor_remainder hφ
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Space)
  let B := Metric.closedBall (0 : Space) (max R 0 + 1)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hpoint (v : Space) (hv : ‖v‖ ≤ 1) (x : Space) :
      ‖testRemainder φ v x‖ ≤ ‖B.indicator (fun _ => C * ‖v‖ ^ 2) x‖ := by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg hC (sq_nonneg _))]
      exact hrem x v
    · have hxnorm : max R 0 + 1 < ‖x‖ := by simpa [B] using hx
      have hxφ : x ∉ tsupport φ := by
        intro hxt
        have hn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxt
        have hR0 : 0 ≤ R := (norm_nonneg x).trans hn
        have hle : R ≤ max R 0 := le_max_left _ _
        linarith
      have hxvφ : x - v ∉ tsupport φ := by
        intro hxt
        have hn : ‖x - v‖ ≤ R := by simpa using hR hxt
        have htri := norm_sub_norm_le x v
        have hmax : R ≤ max R 0 := le_max_left _ _
        linarith
      have hfd : fderiv ℝ φ x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hxt
        exact hxφ (tsupport_fderiv_subset ℝ hxt)
      rw [testRemainder, image_eq_zero_of_notMem_tsupport hxvφ,
        image_eq_zero_of_notMem_tsupport hxφ, hfd]
      simp
  have hbig : (fun v => (eLpNorm (testRemainder φ v) 2 volume).toReal) =O[𝓝 0]
      (fun v => ‖v‖ ^ 2) := by
    rw [isBigO_iff]
    refine ⟨C * (volume B).toReal ^ (1 / 2 : ℝ), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : Space) zero_lt_one] with v hv
    have hv' : ‖v‖ ≤ 1 := (show ‖v‖ < 1 by simpa [Metric.mem_ball, dist_zero_right] using hv).le
    let g : Space → ℝ := B.indicator (fun _ => C * ‖v‖ ^ 2)
    have hle : eLpNorm (testRemainder φ v) 2 volume ≤ eLpNorm g 2 volume :=
      eLpNorm_mono_ae (testRemainder_isTest hφ v).1.continuous.aestronglyMeasurable
        (ae_of_all _ (hpoint v hv'))
    have hformula : eLpNorm g 2 volume =
        ‖C * ‖v‖ ^ 2‖ₑ * volume B ^ (1 / (2 : ℝ≥0∞).toReal) := by
      exact eLpNorm_indicator_const hB.nullMeasurableSet (by norm_num) (by norm_num)
    have hfin : eLpNorm g 2 volume ≠ ⊤ := by
      rw [hformula]
      exact ENNReal.mul_ne_top (by finiteness)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (isCompact_closedBall (0 : Space) _).measure_lt_top.ne)
    have hreal := ENNReal.toReal_mono hfin hle
    rw [hformula, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
    have hnonneg : 0 ≤ C * (volume B).toReal ^ (1 / 2 : ℝ) := by positivity
    simpa [g, Real.norm_of_nonneg, hnonneg, Real.eNorm_eq_ofReal, ENNReal.toReal_ofReal hC,
      Real.rpow_natCast, abs_of_nonneg hC, mul_assoc, mul_left_comm, mul_comm] using hreal
  exact hbig.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

def tangentTranslateDeriv (Λ : (Space → ℂ) → (Space → ℂ) → ℂ) (hΛ : IsTangentForm Λ)
    (φ h : Space → ℂ) (hφ : IsTest φ) (hh : IsTest h) (a : Space) : Space →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun v => -Λ (testTranslate (fun x => fderiv ℝ φ x v) a) h
    map_add' := by
      intro v w
      have ht : testTranslate (fun x => fderiv ℝ φ x (v + w)) a =
          testTranslate (fun x => fderiv ℝ φ x v) a +
            testTranslate (fun x => fderiv ℝ φ x w) a := by
        funext x
        simp [testTranslate, map_add]
      rw [ht, hΛ.add_left _ _ h (testTranslate_isTest (testDirectional_isTest hφ v) a)
        (testTranslate_isTest (testDirectional_isTest hφ w) a) hh]
      ring
    map_smul' := by
      intro c v
      have ht : testTranslate (fun x => fderiv ℝ φ x (c • v)) a =
          (c : ℂ) • testTranslate (fun x => fderiv ℝ φ x v) a := by
        funext x
        simp [testTranslate, map_smul, Complex.real_smul]
      rw [ht, hΛ.smul_left (c : ℂ) _ h (testTranslate_isTest (testDirectional_isTest hφ v) a) hh]
      simp [Complex.real_smul, mul_comm] }

lemma hasFDerivAt_tangentTranslate {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) (a : Space) :
    HasFDerivAt (fun b => Λ (testTranslate φ b) h) (tangentTranslateDeriv Λ hΛ φ h hφ hh a) a := by
  let Dlin : Space →ₗ[ℝ] ℂ :=
    { toFun := fun v => -Λ (testTranslate (fun x => fderiv ℝ φ x v) a) h
      map_add' := by
        intro v w
        have ht : testTranslate (fun x => fderiv ℝ φ x (v + w)) a =
            testTranslate (fun x => fderiv ℝ φ x v) a +
              testTranslate (fun x => fderiv ℝ φ x w) a := by
          funext x
          simp [testTranslate, map_add]
        rw [ht, hΛ.add_left _ _ h (testTranslate_isTest (testDirectional_isTest hφ v) a)
          (testTranslate_isTest (testDirectional_isTest hφ w) a) hh]
        ring
      map_smul' := by
        intro c v
        have ht : testTranslate (fun x => fderiv ℝ φ x (c • v)) a =
            (c : ℂ) • testTranslate (fun x => fderiv ℝ φ x v) a := by
          funext x
          simp [testTranslate, map_smul, Complex.real_smul]
        rw [ht, hΛ.smul_left (c : ℂ) _ h (testTranslate_isTest (testDirectional_isTest hφ v) a) hh]
        simp [Complex.real_smul, mul_comm] }
  have hlin : tangentTranslateDeriv Λ hΛ φ h hφ hh a = LinearMap.toContinuousLinearMap Dlin := rfl
  rw [hlin, hasFDerivAt_iff_isLittleO_nhds_zero]
  let ψ := testTranslate φ a
  have hψ : IsTest ψ := testTranslate_isTest hφ a
  have heq (v : Space) : Λ (testTranslate φ (a + v)) h - Λ (testTranslate φ a) h -
      LinearMap.toContinuousLinearMap Dlin v = Λ (testRemainder ψ v) h := by
    have hψv : testTranslate φ (a + v) = testTranslate ψ v := testTranslate_add φ a v
    rw [hψv]
    change Λ (testTranslate ψ v) h - Λ ψ h - -Λ (testTranslate (fun x => fderiv ℝ φ x v) a) h = _
    have hderiv : testTranslate (fun x => fderiv ℝ φ x v) a = (fun x => fderiv ℝ ψ x v) := by
      funext x
      change fderiv ℝ φ (x - a) v = fderiv ℝ (fun z => φ (z - a)) x v
      rw [fderiv_comp_sub]
    rw [hderiv]
    have hr : testRemainder ψ v = (testTranslate ψ v - ψ) + (fun x => fderiv ℝ ψ x v) := by
      funext x
      rfl
    rw [hr, hΛ.add_left _ _ h ((testTranslate_isTest hψ v).sub hψ)
      (testDirectional_isTest hψ v) hh]
    rw [hΛ.sub_left _ _ h (testTranslate_isTest hψ v) hψ hh]
    ring
  simp_rw [heq]
  obtain ⟨Rh, hRh⟩ := hh.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨Rψ, hRψ⟩ := hψ.2.isCompact.isBounded.subset_closedBall (0 : Space)
  let R := max (max Rψ 0 + 1) Rh
  obtain ⟨C, hbound⟩ := hΛ.bound R
  let K := max C 0 * (eLpNorm h 2 volume).toReal
  have hK : 0 ≤ K := mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
  have hbig : (fun v => Λ (testRemainder ψ v) h) =O[𝓝 0]
      (fun v => (eLpNorm (testRemainder ψ v) 2 volume).toReal) := by
    rw [isBigO_iff]
    refine ⟨K, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : Space) zero_lt_one] with v hv
    have hv' : ‖v‖ ≤ 1 := (show ‖v‖ < 1 by simpa [Metric.mem_ball, dist_zero_right] using hv).le
    have hsrem : tsupport (testRemainder ψ v) ⊆ Metric.closedBall 0 R :=
      (testRemainder_support hRψ hv').trans
        (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hsh : tsupport h ⊆ Metric.closedBall 0 R :=
      hRh.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
    calc
      ‖Λ (testRemainder ψ v) h‖ ≤ C * (eLpNorm (testRemainder ψ v) 2 volume).toReal *
          (eLpNorm h 2 volume).toReal :=
        hbound (testRemainder ψ v) h (testRemainder_isTest hψ v) hh hsrem hsh
      _ ≤ max C 0 * (eLpNorm (testRemainder ψ v) 2 volume).toReal *
          (eLpNorm h 2 volume).toReal := by gcongr; exact le_max_left _ _
      _ = K * ‖(eLpNorm (testRemainder ψ v) 2 volume).toReal‖ := by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        dsimp [K]
        ring
  exact hbig.trans_isLittleO (test_remainder_isLittleO hψ)

lemma fderiv_tangentTranslate {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) (a v : Space) :
    fderiv ℝ (fun b => Λ (testTranslate φ b) h) a v =
      -Λ (testTranslate (fun x => fderiv ℝ φ x v) a) h := by
  have hf := (hasFDerivAt_tangentTranslate hΛ hφ hh a).fderiv
  exact congrArg (fun L : Space →L[ℝ] ℂ => L v) hf

lemma testDirectional_isBigO {φ : Space → ℂ} (hφ : IsTest φ) :
    (fun v => (eLpNorm (fun x => fderiv ℝ φ x v) 2 volume).toReal) =O[𝓝 0] (fun v => v) := by
  let f : Space → ℝ := fun x => ‖fderiv ℝ φ x‖
  have hs : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  have hf : MemLp f 2 volume := hs.continuous.norm.memLp_of_hasCompactSupport (hφ.2.fderiv ℝ).norm
  rw [isBigO_iff]
  refine ⟨(eLpNorm f 2 volume).toReal, ?_⟩
  filter_upwards with v
  have hle : eLpNorm (fun x => fderiv ℝ φ x v) 2 volume ≤ eLpNorm (‖v‖ • f) 2 volume := by
    apply eLpNorm_mono_ae (testDirectional_isTest hφ v).1.continuous.aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      simpa [f, mul_comm] using (fderiv ℝ φ x).le_opNorm v)
  rw [eLpNorm_const_smul] at hle
  have hfin : ‖(‖v‖ : ℝ)‖ₑ * eLpNorm f 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) hf.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul] at hreal
  simpa [Real.norm_of_nonneg, abs_of_nonneg (norm_nonneg v), mul_comm] using hreal

lemma testRemainder_tendsto_zero {φ : Space → ℂ} (hφ : IsTest φ) :
    Tendsto (fun v => (eLpNorm (testRemainder φ v) 2 volume).toReal) (𝓝 0) (𝓝 0) :=
  (test_remainder_isLittleO hφ).trans_tendsto tendsto_id

lemma testDirectional_tendsto_zero {φ : Space → ℂ} (hφ : IsTest φ) :
    Tendsto (fun v => (eLpNorm (fun x => fderiv ℝ φ x v) 2 volume).toReal) (𝓝 0) (𝓝 0) :=
  (testDirectional_isBigO hφ).trans_tendsto tendsto_id

lemma testTranslate_sub_tendsto_zero {φ : Space → ℂ} (hφ : IsTest φ) :
    Tendsto (fun v => (eLpNorm (testTranslate φ v - φ) 2 volume).toReal) (𝓝 0) (𝓝 0) := by
  have hr := testRemainder_tendsto_zero hφ
  have hd := testDirectional_tendsto_zero hφ
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (g := fun v => (eLpNorm (testRemainder φ v) 2 volume).toReal +
      (eLpNorm (fun x => fderiv ℝ φ x v) 2 volume).toReal)
  · intro v
    have heq : testTranslate φ v - φ = testRemainder φ v - (fun x => fderiv ℝ φ x v) := by
      funext x
      simp [testTranslate, testRemainder]
    have hle : eLpNorm (testTranslate φ v - φ) 2 volume ≤
        eLpNorm (testRemainder φ v) 2 volume + eLpNorm (fun x => fderiv ℝ φ x v) 2 volume := by
      rw [heq]
      exact eLpNorm_sub_le (by norm_num)
    have hfin : eLpNorm (testRemainder φ v) 2 volume +
        eLpNorm (fun x => fderiv ℝ φ x v) 2 volume ≠ ⊤ := by
      exact ENNReal.add_ne_top.mpr ⟨(testRemainder_isTest hφ v).memLp.eLpNorm_ne_top,
        (testDirectional_isTest hφ v).memLp.eLpNorm_ne_top⟩
    simpa [ENNReal.toReal_add (testRemainder_isTest hφ v).memLp.eLpNorm_ne_top
      (testDirectional_isTest hφ v).memLp.eLpNorm_ne_top] using ENNReal.toReal_mono hfin hle
  · simpa using hr.add hd

lemma testTranslate_tendsto {φ : Space → ℂ} (hφ : IsTest φ) (a : Space) :
    Tendsto (fun b => (eLpNorm (testTranslate φ b - testTranslate φ a) 2 volume).toReal)
      (𝓝 a) (𝓝 0) := by
  have ht := testTranslate_sub_tendsto_zero (testTranslate_isTest hφ a)
  have hs : Tendsto (fun b : Space => b - a) (𝓝 a) (𝓝 0) := by
    simpa using (tendsto_id.sub tendsto_const_nhds : Tendsto (fun b : Space => b - a) (𝓝 a) (𝓝 (a - a)))
  have hc := ht.comp hs
  have htrans (b : Space) : testTranslate (testTranslate φ a) (b - a) = testTranslate φ b := by
    rw [← testTranslate_add]
    congr 2
    abel
  refine hc.congr' ?_
  filter_upwards with b
  simp only [Function.comp_apply, htrans]

lemma eLpNorm_testTranslate {φ : Space → ℂ} (hφ : IsTest φ) (a : Space) :
    eLpNorm (testTranslate φ a) 2 volume = eLpNorm φ 2 volume := by
  have h := eLpNorm_comp_measurePreserving (p := 2) hφ.1.continuous.aestronglyMeasurable
    (measurePreserving_sub_right (volume : Measure Space) a)
  change eLpNorm (fun x => φ (x - a)) 2 volume = eLpNorm φ 2 volume
  exact h

lemma contDiff_two_tangentTranslate {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) :
    ContDiff ℝ 2 (fun a => Λ (testTranslate φ a) h) := by
  let T := fun a => Λ (testTranslate φ a) h
  have hTd : Differentiable ℝ T := fun a => (hasFDerivAt_tangentTranslate hΛ hφ hh a).differentiableAt
  change ContDiff ℝ (1 + 1) (fun a => Λ (testTranslate φ a) h)
  rw [contDiff_succ_iff_fderiv_apply]
  refine ⟨hTd, by simp, fun v => ?_⟩
  let Q := fun a => Λ (testTranslate (fun x => fderiv ℝ φ x v) a) h
  have heq : (fun a => fderiv ℝ T a v) = fun a => -Q a := by
    funext a
    exact fderiv_tangentTranslate hΛ hφ hh a v
  rw [heq]
  apply ContDiff.neg
  change ContDiff ℝ (0 + 1) Q
  rw [contDiff_succ_iff_fderiv_apply]
  have hQd : Differentiable ℝ Q := fun a =>
    (hasFDerivAt_tangentTranslate hΛ (testDirectional_isTest hφ v) hh a).differentiableAt
  refine ⟨hQd, by simp, fun w => ?_⟩
  have hR : Differentiable ℝ (fun a => Λ
      (testTranslate (fun x => fderiv ℝ (fun y => fderiv ℝ φ y v) x w) a) h) := fun a =>
    (hasFDerivAt_tangentTranslate hΛ (testDirectional_isTest (testDirectional_isTest hφ v) w) hh a).differentiableAt
  have hc : Continuous (fun a => fderiv ℝ Q a w) := by
    dsimp [Q]
    simp_rw [fderiv_tangentTranslate hΛ (testDirectional_isTest hφ v) hh]
    exact hR.continuous.neg
  exact contDiff_zero.mpr hc

lemma fderiv_directional {φ : Space → ℂ} (hφ : IsTest φ) (x v w : Space) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = iteratedFDeriv ℝ 2 φ x ![v, w] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he := fderiv_clm_apply (c := fderiv ℝ φ) (u := fun _ => v) hd (differentiableAt_const v)
  have hev := congrArg (fun L : Space →L[ℝ] ℂ => L w) he
  calc
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = iteratedFDeriv ℝ 2 φ x ![w, v] := by
      simpa [iteratedFDeriv_two_apply] using hev
    _ = iteratedFDeriv ℝ 2 φ x ![v, w] := by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact (hφ.1.contDiffAt.isSymmSndFDerivAt (by simp) v w).symm

lemma iteratedFDeriv_two_tangentTranslate {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h)
    (a v w : Space) :
    iteratedFDeriv ℝ 2 (fun b => Λ (testTranslate φ b) h) a ![v, w] =
      Λ (testTranslate (fun x => iteratedFDeriv ℝ 2 φ x ![v, w]) a) h := by
  let T := fun b => Λ (testTranslate φ b) h
  have hT2 : ContDiff ℝ 2 T := contDiff_two_tangentTranslate hΛ hφ hh
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change fderiv ℝ (fderiv ℝ T) a v w = _
  have hd : DifferentiableAt ℝ (fderiv ℝ T) a :=
    (hT2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) a
  have he := fderiv_clm_apply (c := fderiv ℝ T) (u := fun _ => w) hd (differentiableAt_const w)
  have hev := congrArg (fun L : Space →L[ℝ] ℂ => L v) he
  have hev' : fderiv ℝ (fun b => fderiv ℝ T b w) a v = fderiv ℝ (fderiv ℝ T) a v w := by
    simpa using hev
  calc
    fderiv ℝ (fderiv ℝ T) a v w = fderiv ℝ (fun b => fderiv ℝ T b w) a v := hev'.symm
    _ = -fderiv ℝ (fun b => Λ (testTranslate (fun x => fderiv ℝ φ x w) b) h) a v := by
      have hQ : (fun b => fderiv ℝ T b w) =
          fun b => -Λ (testTranslate (fun x => fderiv ℝ φ x w) b) h := by
        funext b
        exact fderiv_tangentTranslate hΛ hφ hh b w
      rw [hQ]
      change fderiv ℝ (-(fun b => Λ (testTranslate (fun x => fderiv ℝ φ x w) b) h)) a v = _
      rw [fderiv_neg]
      rfl
    _ = Λ (testTranslate (fun x => iteratedFDeriv ℝ 2 φ x ![w, v]) a) h := by
      rw [fderiv_tangentTranslate hΛ (testDirectional_isTest hφ w) hh a v]
      simp only [neg_neg]
      congr 2
      funext x
      exact fderiv_directional hφ x w v
    _ = Λ (testTranslate (fun x => iteratedFDeriv ℝ 2 φ x ![v, w]) a) h := by
      congr 2
      funext x
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact ((hφ.1.contDiffAt.isSymmSndFDerivAt (by simp)) v w).symm

lemma harmonic_tangentTranslate {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) :
    HarmonicOnNhd (fun a => Λ (testTranslate φ a) h) Set.univ := by
  intro a _
  refine ⟨(contDiff_two_tangentTranslate hΛ hφ hh).contDiffAt, ?_⟩
  have hl : ∀ a, (Δ (fun b => Λ (testTranslate φ b) h)) a = 0 := by
    intro a
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp_rw [iteratedFDeriv_two_tangentTranslate hΛ hφ hh]
    rw [← hΛ.sum_left Finset.univ (fun i => testTranslate
      (fun x => iteratedFDeriv ℝ 2 φ x ![e i, e i]) a) h]
    · have hsum : (∑ i, testTranslate (fun x => iteratedFDeriv ℝ 2 φ x ![e i, e i]) a) =
          Δ (testTranslate φ a) := by
        funext x
        rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (testTranslate φ a) e]
        simp only [Finset.sum_apply, testTranslate]
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun A => A ![e i, e i])
          (iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := φ) 2 a x).symm
      rw [hsum]
      exact (harm (testTranslate φ a) h (testTranslate_isTest hφ a) hh).1
    · intro i _
      exact testTranslate_isTest
        (show IsTest (fun x => iteratedFDeriv ℝ 2 φ x ![e i, e i]) from by
          have ht := testDirectional_isTest (testDirectional_isTest hφ (e i)) (e i)
          have heq : (fun x => iteratedFDeriv ℝ 2 φ x ![e i, e i]) =
              fun x => fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e i) := by
            funext x
            exact (fderiv_directional hφ x (e i) (e i)).symm
          rw [heq]
          exact ht) a
    · exact hh
  exact Filter.Eventually.of_forall hl

end ThermalCrystals.Ground.HarmonicTangent
