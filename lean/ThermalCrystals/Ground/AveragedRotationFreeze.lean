module

public import ThermalCrystals.Ground.AveragedRotationContact

/-! # Fixing the weight in the average over rotations -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation

/-- The increment `U (x + s) - U x` of a potential under a displacement. -/
def rotationIncrement (U : Phys → ℝ) (h x : Phys) : ℝ := U (x + h) - U x

/-- Replacing the weight at the centre `x - a` by the weight at `x` costs at most the variation of
the weight times the annular integrals of the potential. -/
theorem held_average_le {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (ψ ρ U : Phys → ℝ) (a h : Phys → A → Phys)
    (annulus : Set Phys) {δ L upper : ℝ} (hδ : 0 ≤ δ)
    (hρ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ x)
    (hψ : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂μ, ∀ x,
      |ψ (x - a z ω) - ψ x| ≤ δ ∧ (x ∉ annulus → ψ (x - a z ω) = ψ x))
    (hAnn : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂μ,
      Integrable (annulus.indicator fun x => ρ x * |U x|) ∧
        Integrable (annulus.indicator fun x => ρ x * |U (x + h z ω)|) ∧
      (∫ x, annulus.indicator (fun x => ρ x * |U x|) x) ≤ L ∧
      (∫ x, annulus.indicator (fun x => ρ x * |U (x + h z ω)|) x) ≤ L)
    (hMoving : Integrable
      (fun p : Phys × (A × Phys) =>
        (ψ (p.2.2 - a p.1 p.2.1) * ρ p.2.2) * rotationIncrement U (h p.1 p.2.1) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (μ.prod volume)))
    (hFrozen : Integrable
      (fun p : Phys × (A × Phys) =>
        (ψ p.2.2 * ρ p.2.2) * rotationIncrement U (h p.1 p.2.1) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (μ.prod volume)))
    (hupper : (∫ z in ball (0 : Phys) 1, ∫ ω,
      (∫ x, (ψ (x - a z ω) * ρ x) * rotationIncrement U (h z ω) x) ∂μ) ≤ upper) :
    IntegrableOn (fun z => ∫ x, (ψ x * ρ x) * ∫ ω, rotationIncrement U (h z ω) x ∂μ)
        (ball (0 : Phys) 1) ∧
      (∫ z in ball (0 : Phys) 1, ∫ x, (ψ x * ρ x) * ∫ ω, rotationIncrement U (h z ω) x ∂μ) ≤
        upper + (volume : Measure Phys).real (ball 0 1) * (2 * δ * L) := by
  classical
  let ν := volume.restrict (ball (0 : Phys) 1)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let F := fun (z : Phys) (ω : A) (x : Phys) =>
    (ψ (x - a z ω) * ρ x) * rotationIncrement U (h z ω) x
  let G := fun (z : Phys) (ω : A) (x : Phys) =>
    (ψ x * ρ x) * rotationIncrement U (h z ω) x
  have hordered : (fun z => ∫ p : A × Phys, G z p.1 p.2 ∂(μ.prod volume)) =ᵐ[ν]
      fun z => ∫ x, (ψ x * ρ x) * ∫ ω, rotationIncrement U (h z ω) x ∂μ := by
    filter_upwards [hFrozen.prod_right_ae] with z hz
    rw [integral_prod_symm _ hz]
    simp only [integral_const_mul]
  have hmove : (fun z => ∫ p : A × Phys, F z p.1 p.2 ∂(μ.prod volume)) =ᵐ[ν]
      fun z => ∫ ω, (∫ x, F z ω x) ∂μ := by
    filter_upwards [hMoving.prod_right_ae] with z hz
    exact integral_prod _ hz
  have hpt : ∀ᵐ z ∂ν, (∫ p : A × Phys, G z p.1 p.2 ∂(μ.prod volume)) ≤
      (∫ p : A × Phys, F z p.1 p.2 ∂(μ.prod volume)) + 2 * δ * L := by
    filter_upwards [hMoving.prod_right_ae, hFrozen.prod_right_ae, hψ, hAnn] with z hf hg hcut hb
    rw [integral_prod _ hg, integral_prod _ hf]
    have hlocal : ∀ᵐ ω ∂μ, ∀ᵐ x ∂(volume : Measure Phys),
        G z ω x - F z ω x ≤ δ *
          (annulus.indicator (fun x => ρ x * |U x|) x +
            annulus.indicator (fun x => ρ x * |U (x + h z ω)|) x) := by
      filter_upwards [hcut] with ω hω
      filter_upwards [hρ] with x hx
      by_cases hxa : x ∈ annulus
      · simp only [indicator_of_mem hxa, G, F, rotationIncrement]
        calc
          _ = ρ x * ((ψ x - ψ (x - a z ω)) * (U (x + h z ω) - U x)) := by ring
          _ ≤ ρ x * (|ψ x - ψ (x - a z ω)| * |U (x + h z ω) - U x|) :=
            mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) hx
          _ ≤ ρ x * (δ * (|U (x + h z ω)| + |U x|)) := by
            apply mul_le_mul_of_nonneg_left _ hx
            apply mul_le_mul
            · simpa only [abs_sub_comm] using (hω x).1
            · exact abs_sub _ _
            · exact abs_nonneg _
            · exact hδ
          _ = _ := by ring
      · simp [G, F, (hω x).2 hxa, indicator_of_notMem hxa]
    have h := integral_freeze_weight_le hδ hf hg hb hlocal (le_refl (∫ ω, (∫ x, F z ω x) ∂μ))
    simpa using h
  refine ⟨hFrozen.integral_prod_left.congr hordered, ?_⟩
  rw [← integral_congr_ae hordered]
  calc
    _ ≤ ∫ z, ((∫ p : A × Phys, F z p.1 p.2 ∂(μ.prod volume)) + 2 * δ * L) ∂ν :=
      integral_mono_ae hFrozen.integral_prod_left
        (hMoving.integral_prod_left.add (integrable_const _)) hpt
    _ ≤ _ := by
      rw [integral_add hMoving.integral_prod_left (integrable_const _), integral_congr_ae hmove,
        integral_const, smul_eq_mul]
      have hvol : ((volume : Measure Phys).restrict (ball (0 : Phys) 1)).real univ =
          (volume : Measure Phys).real (ball (0 : Phys) 1) :=
        measureReal_restrict_apply_univ _
      rw [hvol]
      exact add_le_add hupper le_rfl

end ThermalCrystals.Ground.AveragedRotation
