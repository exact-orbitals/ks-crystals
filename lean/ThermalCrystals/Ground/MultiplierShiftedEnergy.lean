module

public import ThermalCrystals.Ground.MultiplierTwoPole
public import ThermalCrystals.Ground.MultiplierBound

/-! # Testing the field directly in the shifted form -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.Ground.ColumnRegularity

/-- A pointwise relative form bound gives the integrated bound in the same positive
quadratic form. No comparison with an ambient Sobolev graph norm enters the constant. -/
theorem shifted_field_integral {X : Type*} [MeasurableSpace X] {ν : Measure X} (a : X → ℝ)
    (q : Bool → X → ℝ) (hq : ∀ b, Integrable (q b) ν) (pos : ∀ b, 0 ≤ᵐ[ν] q b)
    (ha : AEStronglyMeasurable a ν) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ᵐ x ∂ν, |a x| ≤ C*Real.sqrt (q false x)*Real.sqrt (q true x)) :
    Integrable a ν ∧ |∫ x, a x ∂ν| ≤ C*Real.sqrt (∫ x, q false x ∂ν)*Real.sqrt (∫ x, q true x ∂ν) := by
  let u (b : Bool) (x : X) := Real.sqrt (q b x)
  have ae (b : Bool) : (fun x => (u b x)^2) =ᵐ[ν] q b :=
    (pos b).mono fun _ hx => Real.sq_sqrt hx
  have m (b : Bool) : MemLp (u b) 2 ν :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hq b).aestronglyMeasurable)).mpr ((hq b).congr (ae b).symm)
  have hi : Integrable (fun x => C*(u false x*u true x)) ν := ((m false).integrable_mul (m true)).const_mul C
  have had : Integrable a ν := hi.mono' ha (by simpa [u,Real.norm_eq_abs,mul_assoc] using bound)
  refine ⟨had,?_⟩
  have cs := angular_integral_cauchy (m false) (m true) (.of_forall fun x => Real.sqrt_nonneg _) (.of_forall fun x => Real.sqrt_nonneg _)
  rw [integral_congr_ae (ae false),integral_congr_ae (ae true)] at cs
  calc |∫ x, a x ∂ν| ≤ ∫ x, |a x| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm a (μ := ν)
       _ ≤ ∫ x, C*(u false x*u true x) ∂ν := integral_mono_ae had.abs hi (bound.mono fun x hx => by simpa [u,mul_assoc] using hx)
       _ = C*∫ x, u false x*u true x ∂ν := integral_const_mul _ _
       _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left cs hC

/-- Fubini transfers the two signed bounded tests on the joint column
to the chart-wise shifted quadratic forms of its two localizations. -/
theorem FieldTest.masked_shifted_pair {X Ω H : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : FieldTest) (ν : Measure X) (μ : Measure Ω) [SFinite ν] [SFinite μ]
    (mask : X × Ω → ℝ) (F : X × Ω → H) (M S : X × Ω → ℝ)
    (hm : MemLp (fun w => mask w • F w) 2 (ν.prod μ)) (hM : Measurable M) (hS : Measurable S)
    (q : Bool → X → ℝ) (hq : ∀ b, Integrable (q b) ν) (pos : ∀ b, 0 ≤ᵐ[ν] q b)
    {C : ℝ} (hC : 0 ≤ C)
    (bound : let ψ := fun b w => t.value b (M w) (S w) • (mask w • F w)
      ∀ᵐ x ∂ν, |∫ a, (inner ℂ (ψ false (x,a)) (M (x,a) • ψ true (x,a))).re ∂μ| ≤
        C*Real.sqrt (q false x)*Real.sqrt (q true x)) :
    t.pair M S (maskedColumnMeasure (ν.prod μ) mask F) ≤
      ENNReal.ofReal (C*Real.sqrt (∫ x, q false x ∂ν)*Real.sqrt (∫ x, q true x ∂ν)) := by
  let ψ := fun b w => t.value b (M w) (S w) • (mask w • F w)
  let a := fun w => (inner ℂ (ψ false w) (M w • ψ true w)).re
  obtain ⟨i,val⟩ := t.masked_field_pair (ν.prod μ) mask F hm M S hM hS
  change Integrable a (ν.prod μ) at i
  change _ = ENNReal.ofReal (∫ w, a w ∂ν.prod μ) at val
  rw [val,integral_prod a i]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
    (shifted_field_integral (fun x => ∫ y, a (x,y) ∂μ) q hq pos i.integral_prod_left.aestronglyMeasurable hC bound).2)

end ThermalCrystals.Ground.ColumnRegularity
