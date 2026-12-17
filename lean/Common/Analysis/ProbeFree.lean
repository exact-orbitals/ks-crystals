import Common.Analysis.Defs

/-! # Shared analysis lemmas: ProbeFree

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace CoulombSystems.ProbeFree

open RealAnalysis.C2WeakGradient CoulombSystems

lemma integrableOn_norm_inv_ball (r : ℝ) :
    IntegrableOn (fun z : R3 => ‖z‖⁻¹) (Metric.ball 0 r) vol3 := by
  refine (MeasureTheory.integrableOn_fun_norm_addHaar
    (μ := (volume : Measure R3)) (f := fun τ : ℝ => τ⁻¹)).mpr ?_
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have hint : IntervalIntegrable (fun τ : ℝ => τ) volume 0 r := intervalIntegral.intervalIntegrable_id
  have hintOn : IntegrableOn (fun τ : ℝ => τ) (Ioo 0 r) volume := by
    rcases le_or_gt 0 r with h | h
    · exact hint.1.mono_set Ioo_subset_Ioc_self
    · simp [Ioo_eq_empty_of_le h.le]
  refine hintOn.congr_fun (fun τ hτ => ?_) measurableSet_Ioo
  have hτ0 : τ ≠ 0 := hτ.1.ne'
  field_simp

/-- `∫_{B(0,r)} 1/|z| dz = 2π r²` in `ℝ³`. -/
theorem integral_norm_inv_ball {r : ℝ} (hr : 0 < r) :
    ∫ z in Metric.ball (0 : R3) r, ‖z‖⁻¹ = 2 * Real.pi * r ^ 2 := by
  set f : ℝ → ℝ := (Iio r).indicator (fun τ => τ⁻¹) with hfdef
  have h_ind : ∀ z : R3, (Metric.ball (0 : R3) r).indicator (fun z : R3 => ‖z‖⁻¹) z =
      f ‖z‖ := by
    intro z
    simp only [hfdef, indicator, mem_Iio, Metric.mem_ball, dist_zero_right]
  rw [← integral_indicator measurableSet_ball]
  simp_rw [h_ind]
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure R3)) f]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have hvol : (volume : Measure R3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hIoi : ∫ τ in Ioi (0 : ℝ), τ ^ (3 - 1) • f τ = ∫ τ in Ioo (0 : ℝ) r, τ := by
    have hint_all : IntegrableOn (fun τ : ℝ => τ ^ (3 - 1) • f τ) (Ioi 0) volume := by
      have := (MeasureTheory.integrable_fun_norm_addHaar
        (μ := (volume : Measure R3)) (f := f)).mp (by
          simp_rw [← h_ind]
          rw [integrable_indicator_iff measurableSet_ball]
          exact integrableOn_norm_inv_ball r)
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using this
    have hint_Ioo : IntegrableOn (fun τ : ℝ => τ ^ (3 - 1) • f τ) (Ioo 0 r) volume :=
      hint_all.mono_set Ioo_subset_Ioi_self
    have hint_Ici : IntegrableOn (fun τ : ℝ => τ ^ (3 - 1) • f τ) (Ici r) volume :=
      hint_all.mono_set (Ici_subset_Ioi.mpr hr)
    have hdisj : Disjoint (Ioo (0 : ℝ) r) (Ici r) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt.mpr hx2 hx1.2
    rw [← Ioo_union_Ici_eq_Ioi hr,
      setIntegral_union hdisj measurableSet_Ici hint_Ioo hint_Ici]
    have hzero : ∫ τ in Ici r, τ ^ (3 - 1) • f τ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
      have hnot : ¬ τ < r := not_lt.mpr hτ
      simp [hfdef, hnot]
    rw [hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    have hτ0 : τ ≠ 0 := hτ.1.ne'
    have hτr : τ < r := hτ.2
    simp only [hfdef, indicator_of_mem (mem_Iio.mpr hτr), smul_eq_mul]
    field_simp
  have hIoo : ∫ τ in Ioo (0 : ℝ) r, τ = r ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
    simp
  rw [hIoi, hIoo, hvol]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- `∫_{B(x,r)} 1/|x − y| dy = 2π r²` in `ℝ³`, as a lower integral. -/
theorem lintegral_inv_dist_ball {r : ℝ} (hr : 0 < r) (x : R3) :
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal (dist x y)⁻¹ =
      ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
  have htrans : ∫⁻ y in Metric.ball x r, ENNReal.ofReal (dist x y)⁻¹ =
      ∫⁻ z in Metric.ball (0 : R3) r, ENNReal.ofReal ‖z‖⁻¹ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Metric.ball (0 : R3) r
    · have hxz : x + z ∈ Metric.ball x r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp only [indicator_of_mem hz, indicator_of_mem hxz, dist_self_add_right]
    · have hxz : x + z ∉ Metric.ball x r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [indicator_of_notMem hz, indicator_of_notMem hxz]
  rw [htrans, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_inv_ball r)
    (Eventually.of_forall fun z => inv_nonneg.mpr (norm_nonneg z)), integral_norm_inv_ball hr]


section TestL2

variable {ζ η : R3 → ℝ}

lemma test_memLp (h : ζ ∈ testFns univ) : MemLp ζ 2 vol3 :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

lemma test_gradient_continuous (h : ζ ∈ testFns univ) : Continuous (gradient ζ) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (h.1.continuous_fderiv (by simp))

lemma test_gradient_hasCompactSupport (h : ζ ∈ testFns univ) : HasCompactSupport (gradient ζ) :=
  (h.2.1.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)

lemma test_gradient_memLp (h : ζ ∈ testFns univ) : MemLp (gradient ζ) 2 vol3 :=
  (test_gradient_continuous h).memLp_of_hasCompactSupport (test_gradient_hasCompactSupport h)

lemma integral_norm_sq_eq_norm_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : R3 → E} (hg : MemLp g 2 vol3) : ∫ x, ‖g x‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hg.coeFn_toLp.mono fun x hx => ?_)
  simp only
  rw [hx, real_inner_self_eq_norm_sq]

end TestL2

end CoulombSystems.ProbeFree
