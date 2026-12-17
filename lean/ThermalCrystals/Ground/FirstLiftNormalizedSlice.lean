import ThermalCrystals.Ground.TwoHoleJointRepresentative
import ThermalCrystals.Ground.TwoHoleConormalSlice
import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar
import ThermalCrystals.Ground.PhysicalModeRadialMultiplier

/-! # The real graph mode and the physical angular coefficient on a receiver slice -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Ω" => sphere (0 : Phys) 1
local notation "volY" => (volume : Measure Phys)

private theorem firstLift_sphere_local (k : SphIdx) (v : Ω × Phys → H)
    (hv : MemLp v 2 (sphMeasure.prod volY)) (E : Set Phys) (hE : volY E < ⊤) :
    Integrable (fun p : Ω × Phys => Yk k p.1 • v p) (sphMeasure.prod ((volY).restrict E)) := by
  let μ := sphMeasure.prod ((volY).restrict E)
  have eq : μ = (sphMeasure.prod volY).restrict (univ ×ˢ E) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := sphMeasure) (ν := volY) univ E)
  letI hfin : IsFiniteMeasure ((volY).restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE⟩
  have mv : MemLp v 2 μ := by rw [eq]; exact hv.restrict (univ ×ˢ E)
  have iv : Integrable v μ := mv.integrable (by norm_num)
  obtain ⟨C,hC⟩ := exists_bound_Yk k
  exact Integrable.bdd_smul (𝕜 := ℝ) (φ := fun p : Ω × Phys => Yk k p.1) iv C
    ((continuous_Yk k).comp (continuous_subtype_val.comp continuous_fst)).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hC p.1)

/-- Fubini for one sphere, using the same finite-set tests as ConormalSlice. -/
private theorem firstLift_sphere_slice (k : SphIdx) (U : Ω → Column 3 H) (v : Ω × Phys → H)
    (hu : MemLp U 2 sphMeasure) (hv : StronglyMeasurable v)
    (rep : ∀ᵐ ω ∂sphMeasure, ⇑(U ω) =ᵐ[volY] fun y => v (ω,y)) :
    ⇑(∫ ω, Yk k ω • U ω ∂sphMeasure : Column 3 H) =ᵐ[volY]
      fun y => ∫ ω, Yk k ω • v (ω,y) ∂sphMeasure := by
  have wit : JointRepresentative.Wit (hu.toLp U) v := by
    refine ⟨hv,?_⟩
    filter_upwards [hu.coeFn_toLp,rep] with ω h r
    rw [h]
    exact r
  have mv : MemLp v 2 (sphMeasure.prod volY) := by
    show eLpNorm v 2 (sphMeasure.prod volY) < ⊤
    rw [wit.eLpNorm_eq]
    exact eNorm_lt_top
  set g : Column 3 H := ∫ ω, Yk k ω • U ω ∂sphMeasure with hg
  have hi : Integrable (fun ω : Ω => Yk k ω • U ω) sphMeasure :=
    integrable_Yk_smul k (integrable_of_memLp_sphere hu)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro E _ hE
    exact integrableOn_Lp_of_measure_ne_top g fact_one_le_two_ennreal.elim hE.ne
  · intro E _ hE
    exact (firstLift_sphere_local k v mv E hE).integral_prod_right
  · intro E mE hE
    have hF := firstLift_sphere_local k v mv E hE
    refine ext_inner_left ℂ fun b => ?_
    have h1 : inner ℂ b (∫ y in E, g y) = inner ℂ (indicatorConstLp 2 mE hE.ne b) g :=
      (L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ mE hE.ne b g).symm
    have swap : (∫ y in E, ∫ ω, Yk k ω • v (ω,y) ∂sphMeasure) =
        ∫ ω, (∫ y in E, Yk k ω • v (ω,y)) ∂sphMeasure :=
      (integral_integral_swap (f := fun (ω : Ω) (y : Phys) => Yk k ω • v (ω,y)) hF).symm
    have hi' : Integrable (fun ω : Ω => ∫ y in E, Yk k ω • v (ω,y)) sphMeasure :=
      hF.integral_prod_left
    rw [h1, swap, ← integral_inner hi', hg]
    refine (integral_inner (𝕜 := ℂ) hi (indicatorConstLp 2 mE hE.ne b)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [rep] with ω h
    refine (ConormalSlice.inner_real_smul' _ _ _).trans ?_
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ mE hE.ne b (U ω),
      integral_smul, ConormalSlice.inner_real_smul']
    congr 2
    exact integral_congr_ae (ae_restrict_of_ae h)

/-- No point evaluation of a receiver L² class is used as a continuous map.
The same joint representative supplies all normalized physical modes. -/
theorem firstLift_normalized_slice (U : Column 3 (Column 3 H)) :
    ∃ u : Phys × Phys → H, StronglyMeasurable u ∧ MemLp u 2 volume ∧
      (∀ᵐ x ∂volY, ⇑(U x) =ᵐ[volY] fun y => u (x,y)) ∧
      ∀ (d : ℕ) (a : Fin (2*d+1)), ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)),
        ⇑(normalizedRealMode d a U X) =ᵐ[volY] fun y => AxisBootstrap.degreeLift d a u (X,y) := by
  obtain ⟨u,sm,mu,rep⟩ := JointRepresentative.uncurry_exists (μ := volY) (ν := volY) U
  refine ⟨u,sm,by rwa [Measure.volume_eq_prod],rep,?_⟩
  intro d a
  have m := ae_memLp_sphereSlice (Lp.stronglyMeasurable U)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable U)).mp (Lp.memLp U))
  have radial : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      ⇑(realModeCoefficient ⟨d,a⟩ U r) =ᵐ[volY]
        fun y => angCoeff ⟨d,a⟩ (fun x => u (x,y)) r := by
    filter_upwards [m, ae_sphere_of_ae rep] with r mr hr
    let T : Ω × Phys → Phys × Phys := fun p => (r • (p.1 : Phys),p.2)
    have proj : Continuous (fun p : Ω × Phys => (p.1 : Phys)) :=
      continuous_subtype_val.comp continuous_fst
    have left : Continuous (fun p : Ω × Phys => r • (p.1 : Phys)) :=
      proj.const_smul r
    have meas : Measurable T := (left.prodMk continuous_snd).measurable
    exact firstLift_sphere_slice ⟨d,a⟩ (fun ω => U (r • (ω : Phys))) (u ∘ T) mr (sm.comp_measurable meas) hr
  filter_upwards [ae_lifted_radius d radial] with X hX
  refine (Lp.coeFn_smul (‖X‖⁻¹^d) (realModeCoefficient ⟨d,a⟩ U ‖X‖)).trans ?_
  exact hX.mono fun y hy => congrArg ((‖X‖⁻¹^d) • ·) hy

end ThermalCrystals.Ground.LiftRegularity
