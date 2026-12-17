import ThermalCrystals.Ground.G1ReceiverPolarSlice
import ThermalCrystals.Ground.G1TailEulerReceiverProfile
import ThermalCrystals.Ground.G1PhysicalShellLift
import ThermalCrystals.Ground.G1LogLiftStatements
import ThermalCrystals.Ground.DyadicAssembly

/-! # Receiver tests of the exact upper angular projection -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open private g1_integral_sq_from_lintegral from ThermalCrystals.Ground.G1PhysicalShellLift
open private DyadicAssembly.all_directions from ThermalCrystals.Ground.DyadicAssembly

namespace G2Top
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
private abbrev Angle := ↥(sphere (0 : Phys) 1)

private theorem harmonic_integrable {ν : Measure Phys} [IsFiniteMeasure ν]
    {f : Angle × Phys → K} (hf : MemLp f 2 (sphMeasure.prod ν)) (e : SphIdx) :
    Integrable (fun z : Angle × Phys => Yk e z.1 • f z) (sphMeasure.prod ν) := by
  obtain ⟨C,hC⟩ := exists_bound_Yk e
  have hc : Continuous (fun z : Angle × Phys => Yk e z.1) :=
    ((continuous_Yk e).comp continuous_subtype_val).comp continuous_fst
  exact (hf.integrable (by norm_num)).bdd_smul (φ := fun z : Angle × Phys => Yk e z.1)
    C hc.aestronglyMeasurable (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC z.1)

/-- The angular coefficient is a receiver L² row by Bessel, before
introducing any weak derivatives or any cell-dependent constants. -/
private theorem harmonic_mem {ν : Measure Phys} [IsFiniteMeasure ν]
    {f : Angle × Phys → K} (hf : MemLp f 2 (sphMeasure.prod ν)) (e : SphIdx) :
    MemLp (fun y => ∫ θ : Angle, Yk e θ • f (θ,y) ∂sphMeasure) 2 ν := by
  classical
  have hm := (harmonic_integrable hf e).integral_prod_right.aestronglyMeasurable
  have hi : Integrable (fun z => ‖f z‖^2) (sphMeasure.prod ν) := hf.integrable_norm_pow two_ne_zero
  refine (memLp_two_iff_integrable_sq_norm hm).2 (hi.integral_prod_right.mono' (hm.norm.pow 2) ?_)
  filter_upwards [hi.prod_left_ae,hf.aestronglyMeasurable.prodMk_right] with y hy hmy
  have h : MemLp (fun θ => f (θ,y)) 2 sphMeasure := (memLp_two_iff_integrable_sq_norm hmy).2 hy
  have he := g1_integral_sq_from_lintegral h.aestronglyMeasurable
  rw [lintegral_enorm_sq_eq h, ENNReal.toReal_ofReal (sq_nonneg _)] at he
  change ‖‖∫ θ : Angle, Yk e θ • f (θ,y) ∂sphMeasure‖ ^ 2‖ ≤
    ∫ θ : Angle, ‖f (θ,y)‖ ^ 2 ∂sphMeasure
  rw [Real.norm_of_nonneg (sq_nonneg _), ← he]
  simpa only [Finset.sum_singleton] using bessel_sphere {e} h

private theorem test_restrict {s : ℝ} {φ : Phys → ℝ} (hs : tsupport φ ⊆ ball 0 s)
    (u : Phys → K) :
    (∫ y in ball (0 : Phys) s, φ y • u y) = ∫ y, φ y • u y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from fun h => hy (hs h)),zero_smul]

private theorem test_scale (a : Phys → ℝ) (c : ℝ) (u : Phys → K) :
    (∫ y, a y • c • u y) = c • ∫ y, a y • u y := by
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun _ => smul_comm _ _ _)

private theorem receiver_test_sphere {s : ℝ} (e : SphIdx)
    (f : List (Fin 3) → Angle × Phys → K)
    (hm : ∀ w : List (Fin 3), w.length ≤ 2 → MemLp (f w) 2
      (sphMeasure.prod ((volume : Measure Phys).restrict (ball 0 s))))
    (hw : ∀ᵐ θ ∂sphMeasure, IsHilbertSobolevJetOn (ball 0 s) 2 (fun w y => f w (θ,y))) :
    IsHilbertSobolevJetOn (ball 0 s) 2
      (fun w y => ∫ θ : Angle, Yk e θ • f w (θ,y) ∂sphMeasure) := by
  let ν := (volume : Measure Phys).restrict (ball 0 s)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let F := fun (w : List (Fin 3)) (θ : Angle) (y : Phys) => Yk e θ • f w (θ,y)
  let J := fun w y => ∫ θ, F w θ y ∂sphMeasure
  have lp (w : List (Fin 3)) (h : List.length w ≤ 2) : MemLp (J w) 2 ν :=
    harmonic_mem (ν := ν) (hm w h) e
  have hi (w : List (Fin 3)) (h : List.length w ≤ 2) (a : Phys → ℝ) (ha : Continuous a)
      (hc : HasCompactSupport a) :
      Integrable (fun z : Angle × Phys => a z.2 • F w z.1 z.2) (sphMeasure.prod ν) := by
    obtain ⟨C,hC⟩ := ha.bounded_above_of_compact_support hc
    exact (harmonic_integrable (ν := ν) (hm w h) e).bdd_smul
      (φ := fun z : Angle × Phys => a z.2) C
      (ha.comp continuous_snd).aestronglyMeasurable (.of_forall fun z => hC z.2)
  refine ⟨lp,?_⟩
  intro w h φ hd hc hs v
  refine DyadicAssembly.all_directions (f := J w) (g := fun i => J (i::w)) (lp w h.le)
    (fun i => lp (i::w) (by simpa using h)) φ hd hc hs ?_ v
  intro i
  let a := EuclideanSpace.single i (1:ℝ)
  let D := fun y => fderiv ℝ φ y a
  have hD : Continuous D := (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : tsupport D ⊆ ball 0 s := (tsupport_fderiv_apply_subset ℝ a).trans hs
  have hpair : ∀ᵐ θ ∂sphMeasure, (∫ y, D y • F w θ y ∂ν) = -∫ y, φ y • F (i::w) θ y ∂ν := by
    filter_upwards [hw] with θ hθ
    have hθ' : (∫ y, D y • f w (θ,y)) = -∫ y, φ y • f (i::w) (θ,y) := by
      simpa [D,a,ite_smul] using hθ.weak w h φ hd hc hs a
    rw [show (∫ y, D y • F w θ y ∂ν) = (∫ y, D y • F w θ y) from test_restrict hDs _,
      show (∫ y, φ y • F (i::w) θ y ∂ν) = (∫ y, φ y • F (i::w) θ y) from test_restrict hs _]
    unfold F
    rw [test_scale D (Yk e θ) (fun y => f w (θ,y)),
      test_scale φ (Yk e θ) (fun y => f (i::w) (θ,y)),hθ',smul_neg]
  have hp := g1_receiver_weak_pair_integral sphMeasure ν D φ (F w) (F (i::w))
    (hi w h.le D hD (hc.fderiv_apply ℝ a)) (hi (i::w) (by simpa using h) φ hd.continuous hc) hpair
  exact (test_restrict hDs (J w)).symm.trans (hp.trans (congrArg Neg.neg (test_restrict hs (J (i::w)))))

private theorem sum_receiver_jet {ι : Type*} [Fintype ι] {s : ℝ}
    {f : ι → List (Fin 3) → Phys → K}
    (hw : ∀ d, IsHilbertSobolevJetOn (ball 0 s) 2 (f d)) :
    IsHilbertSobolevJetOn (ball 0 s) 2 (fun w y => ∑ d, f d w y) := by
  let J := fun w y => ∑ d, f d w y
  have lp (w : List (Fin 3)) (h : List.length w ≤ 2) : MemLp (J w) 2 (volume.restrict (ball 0 s)) :=
    memLp_finsetSum _ fun d _ => (hw d).memLp w h
  refine ⟨lp,?_⟩
  intro w h φ hd hc hs v
  refine DyadicAssembly.all_directions (f := J w) (g := fun i => J (i::w)) (lp w h.le)
    (fun i => lp (i::w) (by simpa using h)) φ hd hc hs ?_ v
  intro i
  let a := EuclideanSpace.single i (1:ℝ)
  let D := fun y => fderiv ℝ φ y a
  have hD : Continuous D := (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have l (d : ι) (_ : d ∈ (Finset.univ : Finset ι)) :=
    DyadicAssembly.integrable_test_smul measurableSet_ball ((hw d).memLp w h.le) hD
      (hc.fderiv_apply ℝ a) ((tsupport_fderiv_apply_subset ℝ a).trans hs)
  have r (d : ι) (_ : d ∈ (Finset.univ : Finset ι)) :=
    DyadicAssembly.integrable_test_smul measurableSet_ball
      ((hw d).memLp (i::w) (by simpa using h)) hd.continuous hc hs
  change (∫ y, D y • ∑ d, f d w y) = -∫ y, φ y • ∑ d, f d (i::w) y
  simp only [Finset.smul_sum]
  rw [integral_finsetSum Finset.univ (f := fun d y => D y • f d w y) l,
    integral_finsetSum Finset.univ (f := fun d y => φ y • f d (i::w) y) r, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simpa [D,a,ite_smul] using (hw d).weak w h φ hd hc hs a

private theorem scale_receiver_jet {s : ℝ} {J : List (Fin 3) → Phys → K}
    (h : IsHilbertSobolevJetOn (ball 0 s) 2 J) (c : ℝ) :
    IsHilbertSobolevJetOn (ball 0 s) 2 (fun w y => c • J w y) := by
  refine ⟨fun w hw => (h.memLp w hw).const_smul _,?_⟩
  intro w hw φ hd hc hs v
  have e (y : Phys) : (∑ i, v i • c • J (i::w) y) = c • ∑ i, v i • J (i::w) y := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  simp only [e]
  rw [test_scale (fun y => fderiv ℝ φ y v) c (J w),
    test_scale φ c (fun y => ∑ i, v i • J (i::w) y),h.weak w hw φ hd hc hs v,smul_neg]

/-- At almost every radius the three actual projected arrays at log
order zero are one receiver jet. The exceptional set is chosen before
the harmonic and the smooth test. No projected integrability is assumed. -/
theorem receiver_angular_jet {s t : ℝ} (ht : 0 < t) (k : ℕ) (κ : ℝ)
    (F : Fin (k+1) → List (Fin 3) → Phys × Phys → K)
    (hm : ∀ d, ∀ w : List (Fin 3), w.length ≤ 2 → MemLp (F d w) 2
      (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (hw : ∀ d, ∀ᵐ x ∂(volume : Measure Phys).restrict (g1RungTwoAnnulus t),
      IsHilbertSobolevJetOn (ball 0 s) 2 (fun w y => F d w (x,y))) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo (t/2) (2*t)), ∀ a : Fin (2*k+1),
      IsHilbertSobolevJetOn (ball 0 s) 2
        (fun w y => g1LogScalar k κ (fun _ => 1) 1 (Real.log r) •
          angCoeff ⟨k,a⟩ (fun x => ∑ d, F d w (x,y)) r) := by
  let U := g1RungTwoAnnulus t
  let Y := ball (0 : Phys) s
  let f := fun w z => ∑ d, F d w z
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hJ : ∀ᵐ x ∂(volume : Measure Phys).restrict U,
      IsHilbertSobolevJetOn Y 2 (fun w y => f w (x,y)) := by
    filter_upwards [ae_all_iff.mpr hw] with x hx
    exact sum_receiver_jet (f := fun d w y => F d w (x,y)) hx
  have hS := ae_sphere_of_ae ((ae_restrict_iff' hU.measurableSet).mp hJ)
  have hsub : Ioo (t/2) (2*t) ⊆ Ioi (0 : ℝ) := fun _ h => (half_pos ht).trans h.1
  have hM (w : {w : List (Fin 3) // w.length ≤ 2}) :=
    g1_ae_polar_prod_memLp_shell measurableSet_ball ht
      (show MemLp (f w.val) 2 (volume.restrict (U ×ˢ Y)) from
        memLp_finsetSum _ fun d _ => hm d w.val w.property)
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hS,ae_all_iff.mpr hM,
    ae_restrict_mem measurableSet_Ioo] with r hr hmr hr' a
  apply scale_receiver_jet
  refine receiver_test_sphere ⟨k,a⟩ (fun w z => f w (r • (z.1 : Phys),z.2))
    (fun w h => hmr ⟨w,h⟩) ?_
  filter_upwards [hr] with θ hθ
  apply hθ
  change t/2 < ‖r • (θ : Phys)‖ ∧ ‖r • (θ : Phys)‖ < 2*t
  rw [norm_smul,Real.norm_of_nonneg ((half_pos ht).trans hr'.1).le,norm_eq_of_mem_sphere θ,mul_one]
  exact hr'

end G2Top
end ThermalCrystals.Ground
