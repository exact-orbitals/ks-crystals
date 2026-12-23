module

public import ThermalCrystals.Ground.AveragedRotationFreeze

/-! # Integrability of the moving and the fixed weights -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation

private theorem integrable_prod_of_uniform_slice
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]
    (f : X × Y → ℝ) (hf : Measurable f) (B : ℝ)
    (hSlice : ∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν ∧
      (∫ y, ‖f (x, y)‖ ∂ν) ≤ B) :
    Integrable f (μ.prod ν) ∧ (∫ p, ‖f p‖ ∂μ.prod ν) ≤ μ.real univ * B := by
  have hm : AEStronglyMeasurable f (μ.prod ν) := hf.aestronglyMeasurable
  have hBound : Integrable (fun x => ∫ y, ‖f (x, y)‖ ∂ν) μ := by
    refine (integrable_const B).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hSlice] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hx.2
  have hInt := (integrable_prod_iff hm).mpr ⟨hSlice.mono fun _ h => h.1, hBound⟩
  refine ⟨hInt, ?_⟩
  rw [integral_prod (fun p => ‖f p‖) hInt.norm]
  exact (integral_mono_ae hBound (integrable_const B) (hSlice.mono fun _ h => h.2)).trans_eq
    (by simp [integral_const, smul_eq_mul])

private theorem annular_weighted_increment_integrable {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ U : Phys → ℝ) (h : Phys → A → Phys)
    (annulus : Set Phys) (W : Phys × (A × Phys) → ℝ)
    {L : ℝ} (hρm : Measurable ρ) (hUm : Measurable U)
    (hh : Measurable (fun p : Phys × A => h p.1 p.2)) (hWm : Measurable W)
    (hρ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ x)
    (hW : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂μ, ∀ x,
      (0 ≤ W (z, ω, x) ∧ W (z, ω, x) ≤ 1) ∧ (x ∉ annulus → W (z, ω, x) = 0))
    (hAnn : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂μ,
      Integrable (annulus.indicator fun x => ρ x * |U x|) ∧
      Integrable (annulus.indicator fun x => ρ x * |U (x + h z ω)|) ∧
      (∫ x, annulus.indicator (fun x => ρ x * |U x|) x) ≤ L ∧
      (∫ x, annulus.indicator (fun x => ρ x * |U (x + h z ω)|) x) ≤ L) :
    Integrable (fun p : Phys × (A × Phys) =>
      (W p * ρ p.2.2) * rotationIncrement U (h p.1 p.2.1) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (μ.prod volume)) := by
  let ν := volume.restrict (ball (0 : Phys) 1)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let F := fun p : Phys × (A × Phys) =>
    (W p * ρ p.2.2) * rotationIncrement U (h p.1 p.2.1) p.2.2
  have hx : Measurable (fun p : Phys × (A × Phys) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hh' : Measurable (fun p : Phys × (A × Phys) => h p.1 p.2.1) :=
    hh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hFm : Measurable F :=
    (hWm.mul (hρm.comp hx)).mul ((hUm.comp (hx.add hh')).sub (hUm.comp hx))
  refine (integrable_prod_of_uniform_slice F hFm (L + L) ?_).1
  filter_upwards [hW, hAnn] with z hz hAz
  have hFz : Measurable (fun p : A × Phys => F (z, p)) :=
    hFm.comp (measurable_const.prodMk measurable_id)
  have hSlice : ∀ᵐ ω ∂μ, Integrable (fun x => F (z, ω, x)) volume ∧
      (∫ x, ‖F (z, ω, x)‖) ≤ L + L := by
    filter_upwards [hz, hAz] with ω hWz hA
    obtain ⟨hZero, hShift, hZeroBound, hShiftBound⟩ := hA
    let A₀ := annulus.indicator fun x => ρ x * |U x|
    let A₁ := annulus.indicator fun x => ρ x * |U (x + h z ω)|
    have hDom : ∀ᵐ x ∂(volume : Measure Phys), ‖F (z, ω, x)‖ ≤ A₀ x + A₁ x := by
      filter_upwards [hρ] with x hρx
      obtain ⟨⟨hw₀, hw₁⟩, hout⟩ := hWz x
      by_cases hxA : x ∈ annulus
      · change ‖(W (z, ω, x) * ρ x) * (U (x + h z ω) - U x)‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hw₀ hρx)]
        have hwρ := mul_le_of_le_one_left hρx hw₁
        calc
          _ ≤ ρ x * ‖U (x + h z ω) - U x‖ := mul_le_mul_of_nonneg_right hwρ (norm_nonneg _)
          _ ≤ ρ x * (‖U (x + h z ω)‖ + ‖U x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hρx
          _ = A₀ x + A₁ x := by
            simp only [A₀, A₁, indicator_of_mem hxA, Real.norm_eq_abs, mul_add, add_comm]
      · simp [F, A₀, A₁, hout hxA, indicator_of_notMem hxA]
    have hFx : Measurable (fun x : Phys => F (z, ω, x)) :=
      hFz.comp (measurable_const.prodMk measurable_id)
    have hInt := (hZero.add hShift).mono' hFx.aestronglyMeasurable hDom
    refine ⟨hInt, (integral_mono_ae hInt.norm (hZero.add hShift) hDom).trans ?_⟩
    change (∫ x, A₀ x + A₁ x ∂(volume : Measure Phys)) ≤ L + L
    exact (integral_add hZero hShift).le.trans (add_le_add hZeroBound hShiftBound)
  have hInner := integrable_prod_of_uniform_slice (μ := μ) (ν := (volume : Measure Phys))
    (fun p : A × Phys => F (z, p)) hFz (L + L) hSlice
  exact ⟨hInner.1, by simpa using hInner.2⟩

/-- Bounds on the potential integrated over the annulus that contains the supports of both weights
give integrability of both increments on the product of displacements, orientations and points. -/
theorem moving_held_integrable_of_annulus {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ψ ρ U : Phys → ℝ) (a h : Phys → A → Phys)
    (annulus : Set Phys) {L : ℝ}
    (hψm : Measurable ψ) (hρm : Measurable ρ) (hUm : Measurable U)
    (ham : Measurable (fun p : Phys × A => a p.1 p.2))
    (hhm : Measurable (fun p : Phys × A => h p.1 p.2))
    (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hSupp : ∀ x ∉ annulus, ψ x = 0)
    (hρ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ x)
    (hOutside : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂μ, ∀ x ∉ annulus,
      ψ (x - a z ω) = ψ x)
    (hAnn : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂μ,
      Integrable (annulus.indicator fun x => ρ x * |U x|) ∧
      Integrable (annulus.indicator fun x => ρ x * |U (x + h z ω)|) ∧
      (∫ x, annulus.indicator (fun x => ρ x * |U x|) x) ≤ L ∧
      (∫ x, annulus.indicator (fun x => ρ x * |U (x + h z ω)|) x) ≤ L) :
    Integrable
      (fun p : Phys × (A × Phys) =>
        (ψ (p.2.2 - a p.1 p.2.1) * ρ p.2.2) * rotationIncrement U (h p.1 p.2.1) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (μ.prod volume)) ∧
    Integrable
      (fun p : Phys × (A × Phys) =>
        (ψ p.2.2 * ρ p.2.2) * rotationIncrement U (h p.1 p.2.1) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (μ.prod volume)) := by
  have hx : Measurable (fun p : Phys × (A × Phys) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have ha : Measurable (fun p : Phys × (A × Phys) => a p.1 p.2.1) :=
    ham.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  constructor
  · apply annular_weighted_increment_integrable μ ρ U h annulus _ hρm hUm hhm
      (hψm.comp (hx.sub ha)) hρ _ hAnn
    filter_upwards [hOutside] with z hz
    exact hz.mono fun ω hω x => ⟨hψ _, fun hxA => (hω x hxA).trans (hSupp x hxA)⟩
  · exact annular_weighted_increment_integrable μ ρ U h annulus _ hρm hUm hhm
      (hψm.comp hx) hρ (ae_of_all _ fun _ => ae_of_all _ fun _ x => ⟨hψ x, hSupp x⟩) hAnn

end ThermalCrystals.Ground.AveragedRotation
