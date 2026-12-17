import ThermalCrystals.Ground.AngularProjection
import ThermalCrystals.Ground.TwoHoleDifferenceQuotientLimit

/-! Joint y representatives on almost every x sphere. Transport a
measurable exceptional set before reversing the order of integration. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local notation "Ω" => sphere (0 : Phys) 1
local notation "σ" => sphMeasure
local notation "ν" => (volume.restrict (Ioi (0 : ℝ)))

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def spherePair (r : ℝ) (z : Ω × Phys) : Phys × Phys := (r • (z.1 : Phys), z.2)

private theorem sphere_pair_meas (r : ℝ) : Measurable (spherePair r) :=
  ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk measurable_snd

private theorem sphere_pair_null {P : Phys × Phys → Prop}
    (good : ∀ᵐ z ∂(Measure.prod μ μ), P z) :
    ∀ᵐ r ∂ν, ∀ᵐ z ∂(Measure.prod σ μ), P (spherePair r z) := by
  obtain ⟨N, sub, meas, zero⟩ := exists_measurable_superset_of_null (ae_iff.mp good)
  have outside : ∀ᵐ z ∂(Measure.prod μ μ), z ∉ N := by
    rw [ae_iff]
    simpa using zero
  have fibres : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (x,y) ∉ N := Measure.ae_ae_of_ae_prod outside
  filter_upwards [ae_sphere_of_ae fibres] with r hr
  have avoid : ∀ᵐ z ∂(Measure.prod σ μ), spherePair r z ∉ N :=
    (Measure.ae_prod_iff_ae_ae (p := fun z => spherePair r z ∉ N)
      (meas.compl.preimage (sphere_pair_meas r))).mpr hr
  filter_upwards [avoid] with z hz
  by_contra bad
  exact hz (sub bad)

private theorem sphere_pair_strong {f : Phys × Phys → K}
    (mf : AEStronglyMeasurable f (Measure.prod μ μ)) :
    ∀ᵐ r ∂ν, AEStronglyMeasurable (f ∘ spherePair r) (Measure.prod σ μ) := by
  have eq : ∀ᵐ z ∂(Measure.prod μ μ), f z = mf.mk f z := mf.ae_eq_mk
  filter_upwards [sphere_pair_null eq] with r hr
  have same : f ∘ spherePair r =ᵐ[Measure.prod σ μ] mf.mk f ∘ spherePair r := hr
  exact (mf.stronglyMeasurable_mk.comp_measurable
    (sphere_pair_meas r)).aestronglyMeasurable.congr same.symm

private theorem sphere_pair_mem (u : Ω → Lp K 2 μ) (f : Ω × Phys → K)
    (mu : MemLp u 2 σ) (mf : AEStronglyMeasurable f (Measure.prod σ μ))
    (read : ∀ᵐ ω ∂σ, ⇑(u ω) =ᵐ[μ] fun y => f (ω,y)) :
    MemLp f 2 (Measure.prod σ μ) := by
  apply (memLp_two_iff_integrable_sq_norm mf).mpr
  apply (integrable_prod_iff ((mf.norm.aemeasurable.pow_const 2).aestronglyMeasurable)).mpr
  constructor
  · filter_upwards [read] with ω hω
    have m : MemLp (fun y => f (ω,y)) 2 μ := (Lp.memLp (u ω)).ae_eq hω
    exact (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  · have h := (memLp_two_iff_integrable_sq_norm mu.aestronglyMeasurable).mp mu
    apply h.congr
    filter_upwards [read] with ω hω
    change ‖u ω‖^2 = ∫ y, ‖‖f (ω,y)‖^2‖ ∂μ
    rw [← DifferenceQuotientLimit.integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [hω] with y hy
    rw [hy, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

private theorem sphere_pair_integrable (f : Ω × Phys → K) (mf : MemLp f 2 (Measure.prod σ μ))
    (B : ℝ) (out : ∀ ω y, B < ‖y‖ → f (ω,y) = 0) : Integrable f (Measure.prod σ μ) := by
  let D := (univ : Set Ω) ×ˢ closedBall (0:Phys) B
  have meas : MeasurableSet D := MeasurableSet.univ.prod measurableSet_closedBall
  letI : IsFiniteMeasure ((Measure.prod σ μ).restrict D) := by
    constructor
    rw [Measure.restrict_apply_univ]
    unfold D
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ((isCompact_closedBall (0:Phys) B).measure_lt_top)
  have sub : MemLp f 2 ((Measure.prod σ μ).restrict D) := mf.mono_measure Measure.restrict_le_self
  have hi : Integrable (D.indicator f) (Measure.prod σ μ) :=
    (integrable_indicator_iff meas).mpr (sub.integrable (by norm_num))
  apply hi.congr
  filter_upwards with z
  by_cases hz : z ∈ D
  · exact indicator_of_mem hz _
  · have far : B < ‖z.2‖ := lt_of_not_ge fun h => hz ⟨mem_univ _, mem_closedBall_zero_iff.mpr h⟩
    exact (indicator_of_notMem hz f).trans (out z.1 z.2 far).symm

theorem physical_sphere_slice (u : Lp (Lp K 2 μ) 2 μ) (f : Phys × Phys → K)
    (mf : MemLp f 2 (Measure.prod μ μ)) (B : ℝ) (out : ∀ x y, B < ‖y‖ → f (x,y) = 0)
    (read : ∀ᵐ x ∂μ, ⇑(u x) =ᵐ[μ] fun y => f (x,y)) :
    ∀ᵐ r ∂ν, MemLp (fun ω : Ω => u (r • (ω : Phys))) 2 σ ∧
      Integrable (fun z : Ω × Phys => f (r • (z.1 : Phys), z.2)) (Measure.prod σ μ) ∧
      ∀ᵐ ω : Ω ∂σ, ⇑(u (r • (ω : Phys))) =ᵐ[μ] fun y => f (r • (ω : Phys), y) := by
  have slices := ae_memLp_sphereSlice (Lp.stronglyMeasurable u)
    ((memLp_two_iff_lintegral (Lp.stronglyMeasurable u).aestronglyMeasurable).mp (Lp.memLp u))
  filter_upwards [slices, sphere_pair_strong mf.aestronglyMeasurable, ae_sphere_of_ae read]
    with r mr ms hr
  have mm := sphere_pair_mem _ _ mr ms hr
  exact ⟨mr, sphere_pair_integrable _ mm B (fun ω => out (r • (ω : Phys))), hr⟩

end ThermalCrystals.Ground.ColumnEngine
