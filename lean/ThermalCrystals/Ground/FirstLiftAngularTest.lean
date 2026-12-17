import ThermalCrystals.Ground.G1ReceiverPolarSlice
import ThermalCrystals.Ground.FirstLiftMixedInverse

/-! # Passing a weak receiver test under the actual angular integral -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private abbrev Ω := sphere (0 : Phys) 1

private theorem firstLift_angular_test {s : ℝ} (k : SphIdx)
    (F : Ω × Phys → H)
    (hF : MemLp F 2 (sphMeasure.prod ((volume : Measure Phys).restrict (ball 0 s))))
    {D : Phys → ℝ} (hd : Continuous D) (hs : tsupport D ⊆ ball 0 s) :
    (∫ y, D y • (∫ θ, Yk k θ • F (θ,y) ∂sphMeasure)) =
      ∫ θ, Yk k θ • (∫ y, D y • F (θ,y)) ∂sphMeasure := by
  let ν := (volume : Measure Phys).restrict (ball 0 s)
  letI : IsFiniteMeasure ((volume : Measure Phys).restrict (ball 0 s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have int : Integrable F (sphMeasure.prod ν) := hF.integrable (by norm_num)
  obtain ⟨A,hA⟩ := exists_bound_Yk k
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Phys) s).exists_bound_of_continuousOn hd.continuousOn
  have iy : Integrable (fun z : Ω × Phys => Yk k z.1 • F z) (sphMeasure.prod ν) :=
    Integrable.bdd_smul (𝕜 := ℝ) (φ := fun z : Ω × Phys => Yk k z.1) int A
      (((continuous_Yk k).comp continuous_subtype_val).comp continuous_fst).aestronglyMeasurable
      (.of_forall fun z => hA z.1)
  have hD (y : Phys) (hy : y ∉ ball (0 : Phys) s) : D y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e => hy (hs e))
  have joint : Integrable (fun z : Ω × Phys => D z.2 • (Yk k z.1 • F z)) (sphMeasure.prod ν) := by
    refine Integrable.bdd_smul (𝕜 := ℝ) (φ := fun z : Ω × Phys => D z.2) iy B
      (hd.comp continuous_snd).aestronglyMeasurable ?_
    have mem : ∀ᵐ z ∂sphMeasure.prod ν, z.2 ∈ ball (0 : Phys) s :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_ball)).2
        (.of_forall fun _ => ae_restrict_mem measurableSet_ball)
    exact mem.mono fun z hz => hB _ (ball_subset_closedBall hz)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Phys) s)
    (fun y hy => show D y • (∫ θ, Yk k θ • F (θ,y) ∂sphMeasure) = 0 by rw [hD y hy,zero_smul])]
  calc
    _ = ∫ y, ∫ θ, D y • (Yk k θ • F (θ,y)) ∂sphMeasure ∂ν := by simp only [ν, integral_smul]
    _ = ∫ θ, ∫ y, D y • (Yk k θ • F (θ,y)) ∂ν ∂sphMeasure :=
      (integral_integral_swap (f := fun (θ : Ω) y => D y • (Yk k θ • F (θ,y))) joint).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with θ
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Phys) s)
        (fun y hy => show D y • F (θ,y) = 0 by rw [hD y hy,zero_smul]),← integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      exact smul_comm _ _ _

/-- At almost every radius on the shell the exact angular coefficients
retain every smooth receiver test, on a set independent of the test. -/
theorem FirstLiftMixedSource.angular_receiver
    {r s ε A : ℝ} {i : Fin 3} {u f g : Phys × Phys → H}
    (src : FirstLiftMixedSource r s ε A i u f g)
    {t : ℝ} (ht : 0 < t) (htr : t ≤ r/2)
    (hu : MemLp u 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s))) :
    ∀ᵐ a ∂(volume : Measure ℝ).restrict (Ioo (t/2) (2*t)), ∀ k : SphIdx,
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 s →
      (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • angCoeff k (fun x => u (x,y)) a) =
        -∫ y, φ y • angCoeff k (fun x => f (x,y)) a := by
  have row := src t ht htr
  have ho : IsOpen (g1RungTwoAnnulus t) := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have weak := ae_sphere_of_ae ((ae_restrict_iff' ho.measurableSet).mp row.2.2.2)
  have sub : Ioo (t/2) (2*t) ⊆ Ioi (0:ℝ) := fun a ha => (half_pos ht).trans ha.1
  filter_upwards [g1_ae_polar_prod_memLp_shell measurableSet_ball ht hu,
    g1_ae_polar_prod_memLp_shell measurableSet_ball ht row.1.1,
    ae_mono (Measure.restrict_mono sub le_rfl) weak,ae_restrict_mem measurableSet_Ioo] with a au af ha hi
  intro k φ hd hc hs
  let e := EuclideanSpace.single i (1:ℝ)
  let D (y : Phys) := fderiv ℝ φ y e
  have dc : Continuous D := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hd.continuous_fderiv (by simp))
  have ds : tsupport D ⊆ ball 0 s := (tsupport_fderiv_apply_subset ℝ e).trans hs
  let F (h : Phys × Phys → H) (z : Ω × Phys) := h (a • (z.1 : Phys),z.2)
  change (∫ y, D y • (∫ θ, Yk k θ • F u (θ,y) ∂sphMeasure)) =
    -∫ y, φ y • (∫ θ, Yk k θ • F f (θ,y) ∂sphMeasure)
  rw [firstLift_angular_test k (F u) au dc ds,firstLift_angular_test k (F f) af hd.continuous hs,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ha] with θ hθ
  have hx : a • (θ : Phys) ∈ g1RungTwoAnnulus t := by
    change t/2 < ‖a • (θ : Phys)‖ ∧ ‖a • (θ : Phys)‖ < 2*t
    rw [norm_smul,Real.norm_of_nonneg ((half_pos ht).trans hi.1).le,norm_eq_of_mem_sphere θ,mul_one]
    exact hi
  have test : (∫ y, D y • F u (θ,y)) = -∫ y, φ y • F f (θ,y) := hθ hx φ hd hc hs
  rw [test,smul_neg]

end ThermalCrystals.Ground