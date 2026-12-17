import ThermalCrystals.Ground.ColumnHardy
import ThermalCrystals.SharedWardChartGradient

/-!
# Weak gradients of localised L² kernels

The fibrewise hypothesis is the scalar product rule for the cutoff times
the kernel. Pairing with an arbitrary L² vector transfers this identity to
the Hilbert weak gradient. The localisation and passage to L² classes are
independent of the choice of tagged positions.

Use `ColumnChart.weakGradient_of_entries` for one or two tagged positions.
No ground cell or number of particles enters this argument.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary
open SharedWard

namespace ColumnChart

theorem region_measurable (S : Lattice) (b : Fin 3 → ℝ) :
    MeasurableSet (hardyChartRegion S b) :=
  (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)

theorem cutoff_memLp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Lattice) (b : Fin 3 → ℝ) {F : Cell → H} (hF : MemLp F 2 (cellMeasure S))
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) :
    MemLp (fun y => χ y • S.lift F y) 2 volume := by
  have hD : MeasurableSet (hardyChartRegion S b) := region_measurable S b
  have hchart : MemLp (S.lift F) 2 (volume.restrict (hardyChartRegion S b)) := by
    change MemLp (fun y => F (S.lift id y)) 2 (volume.restrict (hardyChartRegion S b))
    exact hF.comp_measurePreserving (project_chart_preserving S b)
  have hχ : MemLp χ ∞ (volume.restrict (hardyChartRegion S b)) :=
    (smooth.continuous.memLp_top_of_hasCompactSupport compact volume).restrict _
  have hmul : MemLp (fun y => χ y • S.lift F y) 2
      (volume.restrict (hardyChartRegion S b)) := hχ.smul hchart
  have hzero (y : Phys) (hy : y ∉ hardyChartRegion S b) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy' => hy (inside hy')
  have hind : (hardyChartRegion S b).indicator (fun y => χ y • S.lift F y) =
      fun y => χ y • S.lift F y := by
    funext y
    by_cases hy : y ∈ hardyChartRegion S b
    · exact indicator_of_mem hy _
    · simp [indicator_of_notMem hy, hzero y hy]
  rw [← hind, memLp_indicator_iff_restrict hD.nullMeasurableSet]
  exact hmul

theorem cutoff_joint_memLp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] (S : Lattice) (b : Fin 3 → ℝ) (f : Cell → Y → ℂ)
    (hfStrong : StronglyMeasurable (uncurry f))
    (hf : MemLp (uncurry f) 2 ((cellMeasure S).prod ν))
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) :
    MemLp (uncurry fun y p => χ y * f (S.lift id y) p) 2 (volume.prod ν) := by
  let D := hardyChartRegion S b
  let F : Phys × Y → ℂ := fun z => χ z.1 * f (S.lift id z.1) z.2
  have hD : MeasurableSet D := region_measurable S b
  have hchart : MemLp (fun z : Phys × Y => f (S.lift id z.1) z.2) 2
      ((volume.restrict D).prod ν) := by
    change MemLp ((uncurry f) ∘ fun z : Phys × Y => (S.lift id z.1, z.2)) 2
      ((volume.restrict D).prod ν)
    exact hf.comp_measurePreserving ((project_chart_preserving S b).prod (MeasurePreserving.id ν))
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuous smooth.continuous
  have hC0 : 0 ≤ C := (abs_nonneg (χ 0)).trans (hC 0)
  have hm : Measurable (fun z : Phys × Y => (S.lift id z.1, z.2)) :=
    ((measurable_liftId S).comp measurable_fst).prodMk measurable_snd
  have hF : Measurable F :=
    ((Complex.continuous_ofReal.comp smooth.continuous).measurable.comp measurable_fst).mul
      (hfStrong.measurable.comp hm)
  have hmul : MemLp F 2 ((volume.restrict D).prod ν) := by
    apply (hchart.const_smul C).of_le hF.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖χ z.1 * f (S.lift id z.1) z.2‖ ≤ ‖C • f (S.lift id z.1) z.2‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hC0]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  let U : Set (Phys × Y) := D ×ˢ univ
  have hU : MeasurableSet U := hD.prod MeasurableSet.univ
  have hrestr : (volume.prod ν).restrict U = (volume.restrict D).prod ν := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume) (ν := ν) D (univ : Set Y)).symm
  have hzero (y : Phys) (hy : y ∉ D) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy' => hy (inside hy')
  have hind : U.indicator F = uncurry fun y p => χ y * f (S.lift id y) p := by
    funext z
    by_cases hz : z ∈ U
    · exact indicator_of_mem hz _
    · have hy : z.1 ∉ D := fun hy => hz ⟨hy, mem_univ _⟩
      rw [indicator_of_notMem hz]
      change (0 : ℂ) = χ z.1 * f (S.lift id z.1) z.2
      rw [hzero _ hy]
      simp
  rw [← hind, memLp_indicator_iff_restrict hU.nullMeasurableSet, hrestr]
  exact hmul

/-! ## Testing the weak derivative on each fibre -/

theorem complex_weak_of_re_im {f : Phys → ℂ} {g : Fin 3 → Phys → ℂ}
    (hre : RealAnalysis.H1.IsH1Gradient (fun y => (f y).re)
      (fun y => WithLp.toLp 2 (fun a => (g a y).re)))
    (him : RealAnalysis.H1.IsH1Gradient (fun y => (f y).im)
      (fun y => WithLp.toLp 2 (fun a => (g a y).im)))
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (v : Phys) :
    ∫ y, (fderiv ℝ φ y v : ℂ) * f y =
      -∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * g a y := by
  have hf : MemLp f 2 volume := memLp_re_im_iff.mp ⟨hre.1, him.1⟩
  have hg (a : Fin 3) : MemLp (g a) 2 volume := memLp_re_im_iff.mp
    ⟨hre.2.1.eval_piLp a, him.2.1.eval_piLp a⟩
  have hsum : MemLp (fun y => ∑ a, v a • g a y) 2 volume :=
    memLp_finsetSum _ fun a _ => (hg a).const_smul (v a)
  have hL : Integrable (fun y => (fderiv ℝ φ y v : ℂ) * f y) volume := by
    simpa only [Complex.real_smul, Function.comp_apply, ContinuousLinearMap.apply_apply] using
      hf.locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp)))
        (hcs.fderiv_apply ℝ v)
  have hR : Integrable (fun y => (φ y : ℂ) * ∑ a, (v a : ℂ) * g a y) volume := by
    simpa only [Complex.real_smul, smul_eq_mul] using
      hsum.locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport
        hφ.continuous hcs
  apply Complex.ext
  · change RCLike.re (∫ y, (fderiv ℝ φ y v : ℂ) * f y) =
      RCLike.re (-∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * g a y)
    rw [← integral_re hL, map_neg, ← integral_re hR]
    have h := hre.2.2 φ hφ hcs v
    simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, RCLike.ofReal_re, RCLike.ofReal_im,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      Complex.re_sum, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, real_inner_comm, mul_comm, mul_left_comm, mul_assoc,
      Finset.mul_sum] using h
  · change RCLike.im (∫ y, (fderiv ℝ φ y v : ℂ) * f y) =
      RCLike.im (-∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * g a y)
    rw [← integral_im hL, map_neg, ← integral_im hR]
    have h := him.2.2 φ hφ hcs v
    simpa only [RCLike.im_to_complex, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, RCLike.ofReal_re, RCLike.ofReal_im,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      Complex.im_sum, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, real_inner_comm, mul_comm, mul_left_comm, mul_assoc,
      Finset.mul_sum] using h

theorem integrable_test_entry {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] (t : Phys → ℝ) (ht : Continuous t) (htc : HasCompactSupport t)
    (h : Lp ℂ 2 ν) (f : Phys → Y → ℂ)
    (hf : MemLp (uncurry f) 2 (volume.prod ν)) :
    Integrable (fun z : Phys × Y => (t z.1 : ℂ) * (conj (h z.2) * f z.1 z.2))
      (volume.prod ν) := by
  let tc : Phys → ℂ := fun y => (t y : ℂ)
  let u : Phys × Y → ℂ := fun z => tc z.1 * conj (h z.2)
  have htc2 : MemLp tc 2 volume := (ht.memLp_of_hasCompactSupport htc).ofReal
  have hh : MemLp (fun p => conj (h p)) 2 ν := (Lp.memLp h).star
  have huMeas : Measurable u :=
    ((Complex.continuous_ofReal.comp ht).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable h).star.measurable.comp measurable_snd)
  have htcSq : Integrable (fun y => ‖tc y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm htc2.aestronglyMeasurable).mp htc2
  have hhSq : Integrable (fun p => ‖conj (h p)‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have huSq : Integrable (fun z => ‖u z‖ ^ 2) (volume.prod ν) := by
    have heq : (fun z => ‖u z‖ ^ 2) = fun z => ‖tc z.1‖ ^ 2 * ‖conj (h z.2)‖ ^ 2 := by
      funext z
      simp only [u, norm_mul, mul_pow]
    rw [heq]
    exact htcSq.mul_prod hhSq
  have hu : MemLp u 2 (volume.prod ν) :=
    (memLp_two_iff_integrable_sq_norm huMeas.aestronglyMeasurable).mpr huSq
  have hprod : MemLp (u * uncurry f) 1 (volume.prod ν) := hu.mul hf
  have hi : Integrable (u * uncurry f) (volume.prod ν) := memLp_one_iff_integrable.mp hprod
  change Integrable (fun z => u z * f z.1 z.2) (volume.prod ν) at hi
  simpa only [u, tc, mul_assoc] using hi

private theorem hasHilbertWeakGradient_of_entries {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] [MeasurableSpace.CountablyGenerated Y]
    (f : Phys → Y → ℂ) (g : Fin 3 → Phys → Y → ℂ)
    (hfStrong : StronglyMeasurable (uncurry f)) (hgStrong : ∀ a, StronglyMeasurable (uncurry (g a)))
    (hfJoint : MemLp (uncurry f) 2 (volume.prod ν))
    (hgJoint : ∀ a, MemLp (uncurry (g a)) 2 (volume.prod ν))
    (he : ∀ᵐ p ∂ν, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Phys,
      ∫ y, (fderiv ℝ φ y v : ℂ) * f y p =
        -∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * g a y p) :
    HasHilbertWeakGradient (curryL2 ν f) (fun a => curryL2 ν (g a)) := by
  classical
  have hfFin : ∫⁻ z, ‖uncurry f z‖ₑ ^ 2 ∂(volume.prod ν) < (⊤ : ℝ≥0∞) :=
    (memLp_two_iff_lintegral hfStrong.aestronglyMeasurable).mp hfJoint
  have hgFin (a : Fin 3) : ∫⁻ z, ‖uncurry (g a) z‖ₑ ^ 2 ∂(volume.prod ν) < (⊤ : ℝ≥0∞) :=
    (memLp_two_iff_lintegral (hgStrong a).aestronglyMeasurable).mp (hgJoint a)
  have hf := memLp_curryL2 hfStrong hfFin
  have hg (a : Fin 3) := memLp_curryL2 (hgStrong a) (hgFin a)
  have hfSlice : ∀ᵐ y ∂volume, MemLp (f y) 2 ν := ae_memLp_slice hfStrong hfFin
  have hgSlice (a : Fin 3) : ∀ᵐ y ∂volume, MemLp (g a y) 2 ν :=
    ae_memLp_slice (hgStrong a) (hgFin a)
  intro φ hφ hcs v
  have hdφ : Continuous fun y => fderiv ℝ φ y v :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  have hA : Integrable (fun y => fderiv ℝ φ y v • curryL2 ν f y) volume :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hdφ (hcs.fderiv_apply ℝ v)
  have hsum : MemLp (fun y => ∑ a, v a • curryL2 ν (g a) y) 2 volume :=
    memLp_finsetSum _ fun a _ => (hg a).const_smul (v a)
  have hB : Integrable (fun y => φ y • ∑ a, v a • curryL2 ν (g a) y) volume :=
    (hsum.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hcs
  apply ext_inner_left ℂ
  intro h
  change (innerSL ℂ h) _ = (innerSL ℂ h) _
  erw [← (innerSL ℂ h).integral_comp_comm hA]
  rw [map_neg]
  erw [← (innerSL ℂ h).integral_comp_comm hB]
  let gv : Phys → Y → ℂ := fun y p => ∑ a, (v a : ℂ) * g a y p
  have hgvJoint : MemLp (uncurry gv) 2 (volume.prod ν) := by
    exact memLp_finsetSum _ fun a _ => (hgJoint a).const_smul (v a)
  have hL : Integrable (fun z : Phys × Y =>
      (fderiv ℝ φ z.1 v : ℂ) * (conj (h z.2) * f z.1 z.2)) (volume.prod ν) :=
    integrable_test_entry _ hdφ (hcs.fderiv_apply ℝ v) h f hfJoint
  have hR : Integrable (fun z : Phys × Y =>
      (φ z.1 : ℂ) * ∑ a, (v a : ℂ) * (conj (h z.2) * g a z.1 z.2)) (volume.prod ν) := by
    have hr := integrable_test_entry φ hφ.continuous hcs h gv hgvJoint
    apply hr.congr
    exact ae_of_all _ fun z => by
      simp only [gv]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
  have he' : ∀ᵐ p ∂ν, ∫ y, (fderiv ℝ φ y v : ℂ) * (conj (h p) * f y p) =
      -∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * (conj (h p) * g a y p) := by
    filter_upwards [he] with p hp
    calc
      (∫ y, (fderiv ℝ φ y v : ℂ) * (conj (h p) * f y p)) =
          conj (h p) * ∫ y, (fderiv ℝ φ y v : ℂ) * f y p := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by ring
      _ = conj (h p) * (-∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * g a y p) :=
        congrArg (fun z : ℂ => conj (h p) * z) (hp φ hφ hcs v)
      _ = -∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * (conj (h p) * g a y p) := by
        rw [mul_neg, ← integral_const_mul]
        congr 1
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change conj (h p) * ((φ y : ℂ) * ∑ a, (v a : ℂ) * g a y p) = _
          rw [show conj (h p) * ((φ y : ℂ) * ∑ a, (v a : ℂ) * g a y p) =
            (φ y : ℂ) * (conj (h p) * ∑ a, (v a : ℂ) * g a y p) by ring,
            Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
  have hleft : ∀ᵐ y ∂volume, inner ℂ h (fderiv ℝ φ y v • curryL2 ν f y) =
      ∫ p, (fderiv ℝ φ y v : ℂ) * (conj (h p) * f y p) ∂ν := by
    filter_upwards [hfSlice] with y hy
    change ((innerSL ℂ h).restrictScalars ℝ) (fderiv ℝ φ y v • curryL2 ν f y) = _
    rw [map_smul]
    change fderiv ℝ φ y v • inner ℂ h (curryL2 ν f y) = _
    rw [inner_curryL2 h hy, RCLike.real_smul_eq_coe_mul, integral_const_mul]
    rfl
  have hpair (a : Fin 3) (y : Phys) (hy : MemLp (g a y) 2 ν) :
      Integrable (fun p => conj (h p) * g a y p) ν := by
    have hi := L2.integrable_inner (𝕜 := ℂ) h (hy.toLp (g a y))
    exact hi.congr (hy.coeFn_toLp.mono fun p hp => by
      simp only [hp, RCLike.inner_apply, mul_comm])
  have hright : ∀ᵐ y ∂volume, inner ℂ h (φ y • ∑ a, v a • curryL2 ν (g a) y) =
      ∫ p, (φ y : ℂ) * ∑ a, (v a : ℂ) * (conj (h p) * g a y p) ∂ν := by
    filter_upwards [ae_all_iff.2 hgSlice] with y hy
    change ((innerSL ℂ h).restrictScalars ℝ) (φ y • ∑ a, v a • curryL2 ν (g a) y) = _
    rw [map_smul, map_sum]
    simp only [map_smul, RCLike.real_smul_eq_coe_mul]
    change (φ y : ℂ) * ∑ a, (v a : ℂ) * inner ℂ h (curryL2 ν (g a) y) = _
    have hi (a : Fin 3) : inner ℂ h (curryL2 ν (g a) y) =
        ∫ p, conj (h p) * g a y p ∂ν := inner_curryL2 h (hy a)
    simp_rw [hi]
    calc
      (φ y : ℂ) * ∑ a, (v a : ℂ) * ∫ p, conj (h p) * g a y p ∂ν =
          ∑ a, (φ y : ℂ) * ((v a : ℂ) * ∫ p, conj (h p) * g a y p ∂ν) := by
        rw [Finset.mul_sum]
      _ = ∑ a, ∫ p, (φ y : ℂ) * ((v a : ℂ) * (conj (h p) * g a y p)) ∂ν := by
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_const_mul, integral_const_mul]
      _ = ∫ p, ∑ a, (φ y : ℂ) * ((v a : ℂ) * (conj (h p) * g a y p)) ∂ν := by
        rw [integral_finsetSum]
        intro a _
        exact ((hpair a y (hy a)).const_mul (v a : ℂ)).const_mul (φ y : ℂ)
      _ = ∫ p, (φ y : ℂ) * ∑ a, (v a : ℂ) * (conj (h p) * g a y p) ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by
          change (∑ a, (φ y : ℂ) * ((v a : ℂ) * (conj (h p) * g a y p))) =
            (φ y : ℂ) * ∑ a, (v a : ℂ) * (conj (h p) * g a y p)
          rw [Finset.mul_sum]
  calc
    (∫ y, inner ℂ h (fderiv ℝ φ y v • curryL2 ν f y)) =
        ∫ y, ∫ p, (fderiv ℝ φ y v : ℂ) * (conj (h p) * f y p) ∂ν :=
      integral_congr_ae hleft
    _ = ∫ p, ∫ y, (fderiv ℝ φ y v : ℂ) * (conj (h p) * f y p) ∂volume ∂ν :=
      integral_integral_swap hL
    _ = -∫ p, ∫ y, (φ y : ℂ) * ∑ a, (v a : ℂ) * (conj (h p) * g a y p) ∂volume ∂ν := by
      rw [← integral_neg]
      exact integral_congr_ae he'
    _ = -∫ y, ∫ p, (φ y : ℂ) * ∑ a, (v a : ℂ) * (conj (h p) * g a y p) ∂ν ∂volume :=
      congrArg Neg.neg (integral_integral_swap hR).symm
    _ = -∫ y, inner ℂ h (φ y • ∑ a, v a • curryL2 ν (g a) y) :=
      congrArg Neg.neg (integral_congr_ae (hright.mono fun _ hy => hy.symm))

/-! ## Passing from scalar representatives to L² classes -/

private theorem curryL2_real_smul_of_memLp {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} {f : X → Y → ℂ} {x : X} (c : ℝ)
    (h : MemLp (f x) 2 ν) :
    curryL2 ν (fun _ p => (c : ℂ) * f x p) x = c • curryL2 ν f x := by
  have hraw : MemLp (fun p => (c : ℂ) * f x p) 2 ν :=
    MemLp.ae_eq (ae_of_all _ fun p => by simp [RCLike.real_smul_eq_coe_mul]) (h.const_smul c)
  rw [curryL2_of_memLp hraw, curryL2_of_memLp h, ← MemLp.toLp_const_smul c h]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun p => by simp [RCLike.real_smul_eq_coe_mul]

private theorem curryL2_real_smul_of_memLp_raw {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} {f : X → Y → ℂ} {x : X} (c : ℝ)
    (h : MemLp (fun p => (c : ℂ) * f x p) 2 ν) :
    curryL2 ν (fun _ p => (c : ℂ) * f x p) x = c • curryL2 ν f x := by
  by_cases hc : c = 0
  · subst c
    simp [curryL2]
    rw [← MemLp.toLp_zero (MemLp.zero : MemLp (0 : Y → ℂ) 2 ν)]
    apply MemLp.toLp_congr
    exact ae_of_all _ fun p => by simp
  · have hf : MemLp (f x) 2 ν := by
      have hi := h.const_smul c⁻¹
      exact MemLp.ae_eq (ae_of_all _ fun p => by
        simp [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, hc]) hi
    exact curryL2_real_smul_of_memLp c hf

private theorem curryL2_add_of_memLp {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} {f g : X → Y → ℂ} {x : X}
    (hf : MemLp (f x) 2 ν) (hg : MemLp (g x) 2 ν) :
    curryL2 ν (fun _ p => f x p + g x p) x = curryL2 ν f x + curryL2 ν g x := by
  have hraw : MemLp (fun p => f x p + g x p) 2 ν :=
    MemLp.ae_eq (ae_of_all _ fun p => by simp) (hf.add hg)
  rw [curryL2_of_memLp hraw, curryL2_of_memLp hf, curryL2_of_memLp hg,
    ← MemLp.toLp_add hf hg]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun p => by simp

private theorem curryL2_add_ae {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    (f g : Phys → Y → ℂ) (hfStrong : StronglyMeasurable (uncurry f))
    (hgStrong : StronglyMeasurable (uncurry g))
    (hf : MemLp (uncurry f) 2 (volume.prod ν)) (hg : MemLp (uncurry g) 2 (volume.prod ν)) :
    curryL2 ν (fun y p => f y p + g y p) =ᵐ[volume]
      fun y => curryL2 ν f y + curryL2 ν g y := by
  filter_upwards [ae_memLp_slice hfStrong ((memLp_two_iff_lintegral hfStrong.aestronglyMeasurable).mp hf),
    ae_memLp_slice hgStrong ((memLp_two_iff_lintegral hgStrong.aestronglyMeasurable).mp hg)] with y hyf hyg
  exact curryL2_add_of_memLp hyf hyg

theorem congr_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f f' : Phys → H} {g g' : Fin 3 → Phys → H}
    (hw : HasHilbertWeakGradient f g) (hf : f =ᵐ[volume] f') (hg : ∀ a, g a =ᵐ[volume] g' a) :
    HasHilbertWeakGradient f' g' := by
  intro φ hφ hcs v
  have hga : ∀ᵐ y ∂volume, ∀ a, g a y = g' a y := ae_all_iff.2 hg
  calc
    (∫ y, fderiv ℝ φ y v • f' y) = ∫ y, fderiv ℝ φ y v • f y :=
      integral_congr_ae (hf.mono fun y hy => by
        change fderiv ℝ φ y v • f' y = fderiv ℝ φ y v • f y
        rw [hy])
    _ = -∫ y, φ y • ∑ a, v a • g a y := hw φ hφ hcs v
    _ = -∫ y, φ y • ∑ a, v a • g' a y := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hga] with y hy
      simp_rw [hy]

/-- A differentiated smooth cutoff stays in the original chart. -/
theorem gradient_cutoff (S : Lattice) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (a : Fin 3) :
    ContDiff ℝ ∞ (fun x => gradient χ x a) ∧
    HasCompactSupport (fun x => gradient χ x a) ∧
    tsupport (fun x => gradient χ x a) ⊆ hardyChartRegion S b := by
  have hgsm : ContDiff ℝ ∞ (gradient χ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.contDiff.comp (smooth.fderiv_right (by simp))
  have hgts : tsupport (gradient χ) ⊆ tsupport χ :=
    (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ Phys).symm) (map_zero _) _).trans
      (tsupport_fderiv_subset ℝ)
  refine ⟨(PiLp.proj 2 (fun _ : Fin 3 => ℝ) a : Phys →L[ℝ] ℝ).contDiff.comp hgsm, ?_, ?_⟩
  · exact ((compact.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ Phys).symm)).comp_left
      (g := fun w : Phys => w a) (by simp)
  · exact (tsupport_comp_subset (g := fun w : Phys => w a) (by simp) _).trans (hgts.trans inside)

/-- **Generic chart lemma.** If a jointly square-integrable kernel `f : Cell → Y → ℂ` has, for
almost every fibre index, the chart-localized scalar weak gradient with components `gr a`, then
the chart-localized `L²(ν)`-valued function has the Hilbert weak gradient. -/
theorem weakGradient_of_entries {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] [MeasurableSpace.CountablyGenerated Y] (S : Lattice) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b)
    (f : Cell → Y → ℂ) (gr : Fin 3 → Cell → Y → ℂ)
    (hfs : StronglyMeasurable (uncurry f)) (hgs : ∀ a, StronglyMeasurable (uncurry (gr a)))
    (hfj : MemLp (uncurry f) 2 ((cellMeasure S).prod ν))
    (hgj : ∀ a, MemLp (uncurry (gr a)) 2 ((cellMeasure S).prod ν))
    (he : ∀ᵐ p ∂ν, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Phys,
      ∫ x, (fderiv ℝ φ x w : ℂ) * (χ x * f (S.lift id x) p) =
        -∫ x, (φ x : ℂ) * ∑ a, (w a : ℂ) *
          (gradient χ x a * f (S.lift id x) p + χ x * gr a (S.lift id x) p)) :
    HasHilbertWeakGradient (fun x => χ x • curryL2 ν f (S.lift id x))
      (fun a x => gradient χ x a • curryL2 ν f (S.lift id x) +
        χ x • curryL2 ν (gr a) (S.lift id x)) := by
  -- Localise each kernel once, before taking L² classes.
  let cut (t : Phys → ℝ) (k : Cell → Y → ℂ) (x : Phys) (p : Y) := t x * k (S.lift id x) p
  have cut_data (t : Phys → ℝ) (ht : ContDiff ℝ ∞ t) (htc : HasCompactSupport t)
      (hti : tsupport t ⊆ hardyChartRegion S b) (k : Cell → Y → ℂ)
      (hk : StronglyMeasurable (uncurry k)) (hkj : MemLp (uncurry k) 2 ((cellMeasure S).prod ν)) :
      StronglyMeasurable (uncurry (cut t k)) ∧ MemLp (uncurry (cut t k)) 2 (volume.prod ν) ∧
      curryL2 ν (cut t k) =ᵐ[volume] fun x => t x • curryL2 ν k (S.lift id x) := by
    have hlift : Measurable fun z : Phys × Y => (S.lift id z.1, z.2) :=
      ((measurable_liftId S).comp measurable_fst).prodMk measurable_snd
    have hs : StronglyMeasurable (uncurry (cut t k)) := by
      apply Measurable.stronglyMeasurable
      exact ((Complex.continuous_ofReal.comp ht.continuous).measurable.comp measurable_fst).mul
        (hk.measurable.comp hlift)
    have hj := cutoff_joint_memLp S b k hk hkj t ht htc hti
    refine ⟨hs, hj, ?_⟩
    filter_upwards [ae_memLp_slice hs ((memLp_two_iff_lintegral hs.aestronglyMeasurable).mp hj)]
      with x hx
    exact curryL2_real_smul_of_memLp_raw (ν := ν)
      (f := fun (x' : Phys) (p : Y) => k (S.lift id x') p) (x := x) (t x) hx
  -- Add the two terms of the given scalar product rule in the same L² fibre.
  let D (a : Fin 3) (x : Phys) (p : Y) :=
    cut (fun y => gradient χ y a) f x p + cut χ (gr a) x p
  have product (a : Fin 3) :
      StronglyMeasurable (uncurry (D a)) ∧ MemLp (uncurry (D a)) 2 (volume.prod ν) ∧
      curryL2 ν (D a) =ᵐ[volume] fun x =>
        gradient χ x a • curryL2 ν f (S.lift id x) + χ x • curryL2 ν (gr a) (S.lift id x) := by
    obtain ⟨hs,hc,hi⟩ := gradient_cutoff S b χ smooth compact inside a
    obtain ⟨ls,lj,leq⟩ := cut_data (fun x => gradient χ x a) hs hc hi f hfs hfj
    obtain ⟨rs,rj,req⟩ := cut_data χ smooth compact inside (gr a) (hgs a) (hgj a)
    refine ⟨ls.add rs, lj.add rj, ?_⟩
    exact (curryL2_add_ae (cut (fun x => gradient χ x a) f) (cut χ (gr a)) ls rs lj rj).trans
      (leq.add req)
  obtain ⟨hs,hj,eq⟩ := cut_data χ smooth compact inside f hfs hfj
  have hw := hasHilbertWeakGradient_of_entries (cut χ f) D hs (fun a => (product a).1)
    hj (fun a => (product a).2.1) he
  exact congr_ae hw eq (fun a => (product a).2.2)

end ColumnChart
end ThermalCrystals.Ground
