import ThermalCrystals.InteriorHarmonicExcess

/-! Translation, dilation and centering of a distributionally harmonic function in physical space. -/
open MeasureTheory Set Metric
open scoped ContDiff Laplacian ENNReal
noncomputable section
namespace ThermalCrystals.HarmonicDecay
open CoulombSystems
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

def harmonicOnBall (f : Phys → ℝ) (c : Phys) (r : ℝ) : Prop :=
  ∀ φ ∈ testFns (ball c r), (∫ x, Δ φ x * f x) = 0

private def chart (c : Phys) {R : ℝ} (hR : 0 < R) : Phys ≃ₜ Phys :=
  (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft c)

private theorem chart_mem_ball (c : Phys) {R : ℝ} (hR : 0 < R) (s : ℝ) (x : Phys) :
    chart c hR x ∈ ball c (R*s) ↔ x ∈ ball 0 s := by
  change c+R • x ∈ ball c (R*s) ↔ _
  simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  exact mul_lt_mul_iff_right₀ hR

private theorem chart_volume (c : Phys) {R : ℝ} (hR : 0 < R) :
    Measure.map (chart c hR) volume = ENNReal.ofReal (R^3)⁻¹ • (volume : Measure Phys) := by
  change Measure.map ((fun x : Phys => c+x) ∘ (fun y : Phys => R • y)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hR.ne',
    Measure.map_smul, (measurePreserving_add_left (volume : Measure Phys) c).map_eq,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  fun_prop

theorem pull_memLp {p : ℝ≥0∞} {f : Phys → ℝ} {c : Phys} {R s : ℝ} (hR : 0 < R)
    (hf : MemLp f p (volume.restrict (ball c (R*s)))) :
    MemLp (fun x => f (c+R • x)) p (volume.restrict (ball 0 s)) := by
  let e := chart c hR
  have hs : e ⁻¹' ball c (R*s) = ball 0 s := ext fun x => chart_mem_ball c hR s x
  apply (e.toMeasurableEquiv.memLp_map_measure_iff).mp
  rw [←hs]
  change MemLp f p (Measure.map e (volume.restrict (e ⁻¹' ball c (R*s))))
  rw [←Measure.restrict_map e.continuous.measurable measurableSet_ball,chart_volume,
    Measure.restrict_smul]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem pull_ball_integral (f : Phys → ℝ) (c : Phys) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    (∫ x in ball (0:Phys) s, f (c+R • x)) = (R^3)⁻¹ * ∫ x in ball c (R*s), f x := by
  let g := (ball c (R*s)).indicator f
  have he : (ball (0:Phys) s).indicator (fun x => f (c+R • x)) = (fun x => g (c+R • x)) := by
    funext x
    have hm := chart_mem_ball c hR s x
    change c+R • x ∈ ball c (R*s) ↔ _ at hm
    by_cases hx : x ∈ ball (0:Phys) s
    · simp only [g,indicator_of_mem hx,indicator_of_mem (hm.mpr hx)]
    · simp only [g,indicator_of_notMem hx,indicator_of_notMem (mt hm.mp hx)]
  rw [←integral_indicator measurableSet_ball,he,
    Measure.integral_comp_smul_of_nonneg volume (fun y : Phys => g (c+y)) R (hR := hR.le),
    finrank_euclideanSpace_fin,smul_eq_mul,integral_add_left_eq_self,integral_indicator measurableSet_ball]

private theorem chart_dir {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : Phys) (R : ℝ) (x v : Phys) :
    fderiv ℝ (fun y => φ (c+R • y)) x v = R * fderiv ℝ φ (c+R • x) v := by
  have hd : HasFDerivAt (fun y : Phys => c+R • y) (R • ContinuousLinearMap.id ℝ Phys) x :=
    ((hasFDerivAt_id x).const_smul R).const_add c
  have h := (((hφ.differentiable (by simp)) _).hasFDerivAt.comp x hd).fderiv
  change (fderiv ℝ (φ ∘ (fun y => c+R • y)) x) v = _
  rw [h]
  simp

private theorem chart_laplacian {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : Phys) (R : ℝ) (x : Phys) :
    Δ (fun y => φ (c+R • y)) x = R^2 * Δ φ (c+R • x) := by
  have hcomp : ContDiff ℝ ∞ (fun y => φ (c+R • y)) := by fun_prop
  rw [LocalH1.laplacian_eq_sum_dir (hcomp.of_le (by simp)),LocalH1.laplacian_eq_sum_dir (hφ.of_le (by simp)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let p := fun y => fderiv ℝ φ y (eb i)
  have hp : ContDiff ℝ ∞ p := LocalH1.contDiff_dir hφ _
  have he : (fun z => fderiv ℝ (fun y => φ (c+R • y)) z (eb i)) = fun z => R*p (c+R • z) :=
    funext fun z => chart_dir hφ c R z _
  rw [he]
  have hd : DifferentiableAt ℝ (fun z => p (c+R • z)) x :=
    (hp.differentiable (by simp) _).comp x (((hasFDerivAt_id x).const_smul R).const_add c).differentiableAt
  rw [show fderiv ℝ (fun z => R*p (c+R • z)) x = R • fderiv ℝ (fun z => p (c+R • z)) x from hd.hasFDerivAt.const_mul R |>.fderiv]
  simp only [smul_apply,smul_eq_mul,chart_dir hp]
  dsimp [p]; ring

theorem pull_harmonic {f : Phys → ℝ} {c : Phys} {R : ℝ} (hR : 0 < R)
    (hf : harmonicOnBall f c R) : harmonicOnBall (fun x => f (c+R • x)) 0 1 := by
  intro η hη
  let e := chart c hR
  let φ := η ∘ e.symm
  have hinv : (e.symm : Phys → Phys) = fun x => R⁻¹ • (x-c) := by
    funext x
    change R⁻¹ • (-c+x) = _
    rw [sub_eq_neg_add]
  have hφ : ContDiff ℝ ∞ φ := hη.1.comp (by rw [hinv]; fun_prop)
  have hφt : φ ∈ testFns (ball c R) := by
    refine ⟨hφ,hη.2.1.comp_homeomorph _,?_⟩
    rw [show φ = η ∘ e.symm from rfl, tsupport_comp_eq_preimage]
    intro x hx
    have hh := (chart_mem_ball c hR 1 (e.symm x)).mpr (hη.2.2 hx)
    simpa only [←show chart c hR = e from rfl,Homeomorph.apply_symm_apply,mul_one] using hh
  have hid : (fun y => φ (c+R • y)) = η := by funext y; exact congrArg η (e.symm_apply_apply y)
  have hΔ (x) : Δ η x = R^2 * Δ φ (c+R • x) := by simpa only [hid] using chart_laplacian hφ c R x
  simp_rw [hΔ,mul_assoc]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun y : Phys => Δ φ (c+y)*f (c+y)) R (hR := hR.le),finrank_euclideanSpace_fin,
    smul_eq_mul,show (∫ x, Δ φ (c+x)*f (c+x)) = ∫ x, Δ φ x*f x from integral_add_left_eq_self (μ := volume) (fun x : Phys => Δ φ x*f x) c,
    hf φ hφt,mul_zero,mul_zero]

private theorem laplacian_integral_zero {φ : Phys → ℝ} (hφ : φ ∈ testFns univ) :
    (∫ x, Δ φ x) = 0 := by
  let p i := fun y => fderiv ℝ φ y (eb i)
  have ht i : p i ∈ testFns univ := ⟨LocalH1.contDiff_dir hφ.1 _,hφ.2.1.fderiv_apply ℝ _,subset_univ _⟩
  have hz i : (∫ x, fderiv ℝ (p i) x (eb i)) = 0 := by
    have h := RealAnalysis.C2WeakGradient.classical_hasWeakGradient (f := fun _ : Phys => (1:ℝ))
      contDiff_const (p i) (ht i).1 (ht i).2.1 (eb i)
    simpa using h
  simp_rw [LocalH1.laplacian_eq_sum_dir (hφ.1.of_le (by simp))]
  rw [integral_finsetSum _ fun i _ => (LocalH1.contDiff_dir (ht i).1 (eb i)).continuous.integrable_of_hasCompactSupport
    ((ht i).2.1.fderiv_apply ℝ _)]
  exact Finset.sum_eq_zero fun i _ => hz i

theorem sub_const_harmonic {f : Phys → ℝ} {c : Phys} {r : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball c r))) (hh : harmonicOnBall f c r) (m : ℝ) :
    harmonicOnBall (fun x => f x-m) c r := by
  intro φ hφ
  have hΔ := AdjointCoulomb.laplacian_test hφ.1 hφ.2.1
  have hz := laplacian_integral_zero (φ := φ) ⟨hφ.1,hφ.2.1,subset_univ _⟩
  have hi : Integrable (fun x => Δ φ x*f x) volume :=
    integrable_local_test isOpen_ball hf hΔ.1.continuous hΔ.2
      (by
        apply Subset.trans _ hφ.2.2
        apply closure_minimal _ (isClosed_tsupport _)
        intro x hx
        by_contra hn
        apply hx
        rw [LocalH1.laplacian_eq_sum_dir (hφ.1.of_le (by simp))]
        apply Finset.sum_eq_zero
        intro i _
        exact image_eq_zero_of_notMem_tsupport
          (f := fun z => fderiv ℝ (fun y => fderiv ℝ φ y (eb i)) z (eb i))
          (fun hi => hn ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_apply_subset ℝ _) hi)))
  simp_rw [mul_sub]
  rw [integral_sub hi ((hΔ.1.continuous.integrable_of_hasCompactSupport hΔ.2).mul_const m),
    integral_mul_const,hh φ hφ,hz,zero_mul,sub_zero]

end ThermalCrystals.HarmonicDecay
