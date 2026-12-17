import ThermalCrystals.Ground.TwoHoleRadialFubini

/-! # Exact radial means of the physical two-hole quadratic form -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private green_mean_plus green_mean_minus pole_correction_mean from ThermalCrystals.Ground.TwoHoleRadialMean
open private integrable_moving_tag from ThermalCrystals.Ground.TwoHoleRadialFubini

private theorem radial_form_fubini {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Phys} [IsProbabilityMeasure ν] {P : X × Phys → ℝ} {B : X → ℝ} (K m : ℝ)
    (hP : Integrable P (μ.prod ν)) (hB : Integrable B μ)
    (h : ∀ᵐ p ∂μ, (∫ t, P (p,t) ∂ν) = B p-m) :
    Integrable (fun t => K + ∫ p, P (p,t) ∂μ) ν ∧
      (∫ t, K + ∫ p, P (p,t) ∂μ ∂ν) = K+(∫ p, B p ∂μ)-m*μ.real univ := by
  have it : Integrable (fun t => ∫ p, P (p,t) ∂μ) ν := hP.integral_prod_right
  refine ⟨(integrable_const K).add it, ?_⟩
  rw [integral_add (integrable_const K) it, ← integral_integral_swap (f := fun p t => P (p,t)) hP, integral_congr_ae h,
    integral_sub hB (integrable_const _), integral_const, probReal_univ, one_smul, integral_const, smul_eq_mul]
  ring

namespace GroundCell
open private regular_shift_left regular_shift_right from ThermalCrystals.Ground.TwoHoleRadialMean
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- The complete column form inherits the single-tag radial mean on the exterior.
Absolute joint integrability comes from the physical Green kernel and the column mass. -/
theorem twoHoleRegularForm_radial_left {n : ℕ} (hN : M.q*l^3=n+2)
    (g : GreenLocalRepresentative S E.cell.green) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (c R : Cell) (x y : Phys) (v : ColumnSpace' S n)
    (hfit : ‖x‖+r < greenInjectivityRadius S)
    (he : ∀ᵐ p ∂twoHoleColumnMeasure v, ∀ i, TorusDistGe S r ((p.2.2.2 i).1-(c+greenProjection S x)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ c → TorusDistGe S r ((c+greenProjection S x)-nucleusCell M l hl j t))
    (hp : TorusDistGe S r ((R+greenProjection S y)-(c+greenProjection S x)))
    (hbase : Integrable (fun p : ColumnIndex' n => E.twoHoleRegularPotential hN g c R
      (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y p.2.2.2 * ‖v p‖^2) (columnMeasure' S n)) :
    let F (a b : Phys) := E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b v
    Integrable (fun t => F (x+t) y) (twoHoleRadialLaw ρ) ∧
    (∫ t, F (x+t) y ∂twoHoleRadialLaw ρ) = F x y-(pointShortMass ρ/(S).vol)*‖v‖^2 := by
  let μ := twoHoleColumnMeasure v
  let ν := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure ν := twoHoleRadialLaw_probability hρ
  let X := c+greenProjection S x
  let Y := R+greenProjection S y
  let Z := twoHoleSiteCharge M l hl c
  let Q (p : ColumnIndex' n) := p.2.2.2
  let V (a b : Phys) (p : ColumnIndex' n) := E.twoHoleRegularPotential hN g c R
    (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b (Q p)
  let P (p : ColumnIndex' n × Phys) := V (x+p.2) y p.1
  let W (p : ColumnIndex' n) := twoHoleTaggedPotential M l hl g.value (Q p)
  let A (p : ColumnIndex' n) := V x y p-g.value (Y-X)-W p X-Z*twoHolePoleCorrection g x
  let B (t : Phys) := g.value ((Y-X) - greenProjection S t)
  let C (t : Phys) := Z*twoHolePoleCorrection g (x+t)
  have hQ : Measurable Q := measurable_snd.comp (measurable_snd.comp measurable_snd)
  obtain ⟨hW,hFix⟩ := integrable_moving_tag μ M l hl g E.cell.green_eq hρ X hQ he
  have h0 : Integrable (V x y) μ := (integrable_twoHoleColumnMeasure_iff v _).2 hbase
  have hA : Integrable A μ := ((h0.sub (integrable_const _)).sub hFix).sub (integrable_const _)
  have hB : Integrable B ν := (green_mean_minus g E.cell.green_eq hρ (Y-X)).1
  have hC : Integrable C ν := ((pole_correction_mean g hρ x hfit.le).1).const_mul Z
  have hj : Integrable P (μ.prod ν) := by
    apply (((hA.comp_fst ν).add (hB.comp_snd μ)).add (hW.add (hC.comp_snd μ))).congr
    filter_upwards with p
    exact (regular_shift_left E hN g c R x y p.2 (Q p.1)).symm
  have hm : ∀ᵐ p ∂μ, (∫ t, P (p,t) ∂ν) = V x y p - pointShortMass ρ/(S).vol := by
    filter_upwards [he] with p h
    exact (E.twoHoleRegularPotential_radial_left hN g hρ c R x y (Q p) hfit h hn hp).2
  have h := radial_form_fubini (twoHoleKineticForm v) (pointShortMass ρ/(S).vol) hj h0 hm
  have mass : μ.real univ = ‖v‖^2 := by
    rw [measureReal_def,twoHoleColumnMeasure_univ,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [mass] at h
  simpa only [integral_twoHoleColumnMeasure, μ,P,V,Q,twoHoleRegularForm] using h

/-- The complete column form inherits the single-tag radial mean on the exterior.
Absolute joint integrability comes from the physical Green kernel and the column mass. -/
theorem twoHoleRegularForm_radial_right {n : ℕ} (hN : M.q*l^3=n+2)
    (g : GreenLocalRepresentative S E.cell.green) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (c R : Cell) (x y : Phys) (v : ColumnSpace' S n)
    (hfit : ‖y‖+r < greenInjectivityRadius S)
    (he : ∀ᵐ p ∂twoHoleColumnMeasure v, ∀ i, TorusDistGe S r ((p.2.2.2 i).1-(R+greenProjection S y)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ R → TorusDistGe S r ((R+greenProjection S y)-nucleusCell M l hl j t))
    (hp : TorusDistGe S r ((R+greenProjection S y)-(c+greenProjection S x)))
    (hbase : Integrable (fun p : ColumnIndex' n => E.twoHoleRegularPotential hN g c R
      (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y p.2.2.2 * ‖v p‖^2) (columnMeasure' S n)) :
    let F (a b : Phys) := E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b v
    Integrable (fun t => F x (y+t)) (twoHoleRadialLaw ρ) ∧
    (∫ t, F x (y+t) ∂twoHoleRadialLaw ρ) = F x y-(pointShortMass ρ/(S).vol)*‖v‖^2 := by
  let μ := twoHoleColumnMeasure v
  let ν := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure ν := twoHoleRadialLaw_probability hρ
  let X := c+greenProjection S x
  let Y := R+greenProjection S y
  let Z := twoHoleSiteCharge M l hl R
  let Q (p : ColumnIndex' n) := p.2.2.2
  let V (a b : Phys) (p : ColumnIndex' n) := E.twoHoleRegularPotential hN g c R
    (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b (Q p)
  let P (p : ColumnIndex' n × Phys) := V x (y+p.2) p.1
  let W (p : ColumnIndex' n) := twoHoleTaggedPotential M l hl g.value (Q p)
  let A (p : ColumnIndex' n) := V x y p-g.value (Y-X)-W p Y-Z*twoHolePoleCorrection g y
  let B (t : Phys) := g.value ((Y-X) + greenProjection S t)
  let C (t : Phys) := Z*twoHolePoleCorrection g (y+t)
  have hQ : Measurable Q := measurable_snd.comp (measurable_snd.comp measurable_snd)
  obtain ⟨hW,hFix⟩ := integrable_moving_tag μ M l hl g E.cell.green_eq hρ Y hQ he
  have h0 : Integrable (V x y) μ := (integrable_twoHoleColumnMeasure_iff v _).2 hbase
  have hA : Integrable A μ := ((h0.sub (integrable_const _)).sub hFix).sub (integrable_const _)
  have hB : Integrable B ν := (green_mean_plus g E.cell.green_eq hρ (Y-X)).1
  have hC : Integrable C ν := ((pole_correction_mean g hρ y hfit.le).1).const_mul Z
  have hj : Integrable P (μ.prod ν) := by
    apply (((hA.comp_fst ν).add (hB.comp_snd μ)).add (hW.add (hC.comp_snd μ))).congr
    filter_upwards with p
    exact (regular_shift_right E hN g c R x y p.2 (Q p.1)).symm
  have hm : ∀ᵐ p ∂μ, (∫ t, P (p,t) ∂ν) = V x y p - pointShortMass ρ/(S).vol := by
    filter_upwards [he] with p h
    exact (E.twoHoleRegularPotential_radial_right hN g hρ c R x y (Q p) hfit h hn hp).2
  have h := radial_form_fubini (twoHoleKineticForm v) (pointShortMass ρ/(S).vol) hj h0 hm
  have mass : μ.real univ = ‖v‖^2 := by
    rw [measureReal_def,twoHoleColumnMeasure_univ,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [mass] at h
  simpa only [integral_twoHoleColumnMeasure, μ,P,V,Q,twoHoleRegularForm] using h

end GroundCell
end ThermalCrystals.Ground
