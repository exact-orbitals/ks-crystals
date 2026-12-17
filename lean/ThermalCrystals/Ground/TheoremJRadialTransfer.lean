import ThermalCrystals.Ground.TheoremJBSourceColumn

/-!
# Theorem J (R-inst-B): radial transfer between chart dimensions

Statements about `(‖X‖, y)` move between the charts `ℝ^m × ℝ³` of different tag dimensions `m`:

* `ae_of_ae_norm`: if `‖x‖ ∈ A` for almost every `x` of a finite-dimensional space (`A` measurable),
  then almost every `r > 0` lies in `A`;
* `ae_prod_of_ae_prod_norm`: the product version, inverse to `ae_prod_norm_of_ae`;
* `ae_radial_transfer`: a measurable `(radius, receiver)` property that holds at `(‖X‖, y)` for
  almost every `(X, y)` of one chart holds so on every other chart;
* `eq_of_norm_eq_of_ae_radial`: a function continuous on a product ball that agrees almost
  everywhere with a function of `(‖X‖, y)` depends on `X` only through `‖X‖` (reflections).
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground

section Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Radial null sets, converse direction.** -/
theorem ae_of_ae_norm (μ : Measure E) [μ.IsAddHaarMeasure] {A : Set ℝ} (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂μ, ‖x‖ ∈ A) : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ∈ A := by
  have hk : ∀ k : ℕ, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ∉ Aᶜ ∩ Ioo (0 : ℝ) k := by
    intro k
    set N := Aᶜ ∩ Ioo (0 : ℝ) k with hN
    have hNm : MeasurableSet N := hA.compl.inter measurableSet_Ioo
    let f : ℝ → ℝ := N.indicator 1
    have hint := integral_fun_norm_addHaar μ f
    have hL : ∫ x, f ‖x‖ ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h] with x hx
      have : ‖x‖ ∉ N := fun hm => hm.1 hx
      simp [f, this]
    rw [hL] at hint
    have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
    have hb : μ.real (ball (0 : E) 1) ≠ 0 :=
      (ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne).ne'
    have hI : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ E - 1) • f y = 0 := by
      have h1 := (smul_eq_zero.mp hint.symm).resolve_left hd
      exact (smul_eq_zero.mp h1).resolve_left hb
    let φ : ℝ → ℝ := fun y => y ^ (Module.finrank ℝ E - 1)
    have hg : (fun y => y ^ (Module.finrank ℝ E - 1) • f y) = N.indicator φ := by
      funext y
      by_cases hy : y ∈ N <;> simp [f, φ, hy]
    rw [hg] at hI
    have hφN : IntegrableOn φ N := by
      refine ((continuous_pow _).integrableOn_Icc (a := (0 : ℝ)) (b := k)).mono_set ?_
      intro y hy
      exact ⟨hy.2.1.le, hy.2.2.le⟩
    have hint' : Integrable (N.indicator φ) (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrable_indicator_iff hNm).2 hφN).restrict
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] N.indicator φ := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
      by_cases hyN : y ∈ N
      · simp only [indicator_of_mem hyN, φ, Pi.zero_apply]
        exact pow_nonneg (le_of_lt hy) _
      · simp [indicator_of_notMem hyN]
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint').1 hI
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hz
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hz] with y hy hy0 hyN
    have e := hy hy0
    rw [indicator_of_mem hyN] at e
    exact (pow_ne_zero _ (ne_of_gt hy0)) e
  have hall := ae_all_iff.2 hk
  filter_upwards [hall, ae_restrict_mem measurableSet_Ioi] with r hr hr0
  obtain ⟨k, hk⟩ := exists_nat_gt r
  by_contra hA'
  exact hr k ⟨hA', hr0, hk⟩

/-- **Product version of `ae_of_ae_norm`.** -/
theorem ae_prod_of_ae_prod_norm (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ]
    {A : Set (ℝ × Phys)} (hA : MeasurableSet A)
    (h : ∀ᵐ z ∂(μ.prod (volume : Measure Phys)), (‖z.1‖, z.2) ∈ A) :
    ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), (r, y) ∈ A := by
  have hm : MeasurableSet {z : E × Phys | (‖z.1‖, z.2) ∈ A} :=
    (measurable_norm.comp measurable_fst).prodMk measurable_snd hA
  have key := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := μ) (ν := (volume : Measure Phys)) hm).1 h
  have key' := (Measure.ae_ae_comm (p := fun (X : E) (y : Phys) => (‖X‖, y) ∈ A) hm).1 key
  filter_upwards [key'] with y hy
  exact ae_of_ae_norm μ (A := {r | (r, y) ∈ A})
    ((measurable_id.prodMk measurable_const) hA) hy

/-- **Radial transfer between charts.** -/
theorem ae_radial_transfer {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [Nontrivial E']
    (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ]
    (μ' : Measure E') [μ'.IsAddHaarMeasure] [SFinite μ']
    {A : Set (ℝ × Phys)} (hA : MeasurableSet A)
    (h : ∀ᵐ z ∂(μ.prod (volume : Measure Phys)), (‖z.1‖, z.2) ∈ A) :
    ∀ᵐ z ∂(μ'.prod (volume : Measure Phys)), (‖z.1‖, z.2) ∈ A :=
  ae_prod_norm_of_ae μ' hA (ae_prod_of_ae_prod_norm μ hA h)

/-- **Transfer to a product chart with any receiver.** -/
theorem ae_prod_norm_of_ae' (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {A : Set (ℝ × Y)} (hA : MeasurableSet A)
    (h : ∀ᵐ y ∂ν, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), (r, y) ∈ A) :
    ∀ᵐ z ∂(μ.prod ν), (‖z.1‖, z.2) ∈ A := by
  have hm : MeasurableSet {z : E × Y | (‖z.1‖, z.2) ∈ A} :=
    (measurable_norm.comp measurable_fst).prodMk measurable_snd hA
  have key := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := μ) (ν := ν) hm).2
  refine key ((Measure.ae_ae_comm (p := fun (X : E) (y : Y) => (‖X‖, y) ∈ A) hm).2 ?_)
  filter_upwards [h] with y hy
  exact ae_norm_of_ae μ (P := fun r => (r, y) ∈ A) hy

end Radial

/-- **Continuous almost-radial functions are radial.** On a product of balls in
`ℝ^m × ℝ³`, a continuous function that agrees almost everywhere with a function of `(‖X‖, y)`
takes equal values at points with the same `‖X‖` and the same `y`. -/
theorem eq_of_norm_eq_of_ae_radial {m : ℕ} {a b : ℝ} {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : EuclideanSpace ℝ (Fin m) × Phys → T}
    (hf : ContinuousOn f (ball (0 : EuclideanSpace ℝ (Fin m)) a ×ˢ ball (0 : Phys) b))
    (P : ℝ × Phys → T)
    (h : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin m) × Phys)),
      z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) a ×ˢ ball (0 : Phys) b → f z = P (‖z.1‖, z.2))
    {z z' : EuclideanSpace ℝ (Fin m) × Phys}
    (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) a ×ˢ ball (0 : Phys) b)
    (hn : ‖z.1‖ = ‖z'.1‖) (hy : z.2 = z'.2) : f z = f z' := by
  let U := ball (0 : EuclideanSpace ℝ (Fin m)) a ×ˢ ball (0 : Phys) b
  have hUo : IsOpen U := isOpen_ball.prod isOpen_ball
  let R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    Submodule.reflection (ℝ ∙ (z.1 - z'.1))ᗮ
  have hRz : R z.1 = z'.1 := Submodule.reflection_sub hn
  let Φ : EuclideanSpace ℝ (Fin m) × Phys → EuclideanSpace ℝ (Fin m) × Phys :=
    fun w => (R w.1, w.2)
  have hΦm : MeasurePreserving Φ volume volume :=
    (R.measurePreserving).prod (MeasurePreserving.id (volume : Measure Phys))
  have hball : ∀ w, Φ w ∈ U ↔ w ∈ U := by
    intro w
    simp only [U, Φ, mem_prod, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  have h1 : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin m) × Phys)),
      Φ w ∈ U → f (Φ w) = P (‖(Φ w).1‖, (Φ w).2) :=
    hΦm.quasiMeasurePreserving.ae h
  have hae : (fun w => f (Φ w)) =ᵐ[volume.restrict U] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    filter_upwards [h, h1] with w hw hw1 hwb
    have e := hw1 ((hball w).2 hwb)
    have hn' : ‖(Φ w).1‖ = ‖w.1‖ := LinearIsometryEquiv.norm_map R w.1
    rw [hn'] at e
    exact e.trans (hw hwb).symm
  have hc : ContinuousOn (fun w => f (Φ w)) U := by
    refine hf.comp (by fun_prop) fun w hw => (hball w).2 hw
  have heq := Measure.eqOn_of_ae_eq hae hc hf (by rw [hUo.interior_eq]; exact subset_closure)
  have := heq hz
  simp only [Φ, hRz] at this
  rw [← this]
  congr 1
  exact Prod.ext rfl (by simp [hy])

end ThermalCrystals.Ground
