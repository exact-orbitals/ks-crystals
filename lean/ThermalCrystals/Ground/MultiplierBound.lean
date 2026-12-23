module

public import ThermalCrystals.Ground.MultiplierPaddedCost
public import ThermalCrystals.Ground.MultiplierPair

/-! # The integrated bound for the localizations to the two signs of the field -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The coordinate paths at one chart/spectator configuration. The padded
mask and each input gradient bound refer to the common configuration at time zero. -/
structure PaddedFieldSlices (ι : Type*) [Fintype ι] (M S χ χ' A D : ℝ) where
  (field count mask : ι → ℝ → ℝ)
  (df ds dm : ι → ℝ)
  (field_zero : ∀ i, field i 0=M)
  (count_zero : ∀ i, count i 0=S)
  (mask_zero : ∀ i, mask i 0=χ)
  (field_deriv : ∀ i, HasDerivAt (field i) (df i) 0)
  (count_deriv : ∀ i, HasDerivAt (count i) (ds i) 0)
  (mask_deriv : ∀ i, HasDerivAt (mask i) (dm i) 0)
  (count_one : 1 ≤ S)
  (dominated : χ^2 ≤ χ'^2)
  (mask_gradient : ∑ i, (dm i)^2 ≤ A*χ'^2)
  (field_gradient : ∑ i, (df i)^2 ≤ D*S)
  (count_gradient : ∑ i, (ds i)^2 ≤ D*S)

/-- Ordinary mass plus the squared derivatives of the full bounded localizer. -/
def PaddedFieldSlices.cost {ι : Type*} [Fintype ι] {M S χ χ' A D : ℝ}
    (s : PaddedFieldSlices ι M S χ χ' A D) (t : FieldTest) (b : Bool) : ℝ :=
  (χ*t.value b M S)^2 + ∑ i, (deriv (fun r => s.mask i r*t.value b (s.field i r) (s.count i r)) 0)^2

theorem measurable_factorEnvelope {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Measurable (factorEnvelope f) := by
  have h₁ := h.continuous.measurable
  have h₂ := (h.continuous_deriv (by norm_num)).measurable
  unfold factorEnvelope
  fun_prop

/-- The complete localization and ordinary mass cost, integrated against the original column,
is bounded by the field moment bound on the *next* masked-column measure. The dimension and
each field truncation are absent from the constant. -/
theorem FieldTest.masked_padded_envelope_bound {Ω H ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H] (t : FieldTest) (b : Bool)
    (μ : Measure Ω) (M S χ χ' : Ω → ℝ) (F : Ω → H) (hM : Measurable M) (hS : Measurable S)
    (hm : MemLp (fun x => χ' x • F x) 2 μ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (s : ∀ x, PaddedFieldSlices ι (M x) (S x) (χ x) (χ' x) A D) :
    (∫⁻ x, ENNReal.ofReal ((s x).cost t b*‖F x‖^2) ∂μ) ≤
      ENNReal.ofReal (1+2*A+8*D)*t.totalBound M S (maskedColumnMeasure μ χ' F) := by
  let P := fun x => |t.p (Real.log (fieldBracket (M x)))| + |deriv t.p (Real.log (fieldBracket (M x)))|
  let Q := fun x => |t.q (Real.log (S x))| + |deriv t.q (Real.log (S x))|
  let C := 1+2*A+8*D
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have md : AEMeasurable (fun x => ENNReal.ofReal ((χ' x)^2*‖F x‖^2)) μ := by
    have eq (x : Ω) : (χ' x)^2*‖F x‖^2 = ‖χ' x • F x‖^2 := by simp [norm_smul,mul_pow]
    simp_rw [eq]
    exact (hm.aestronglyMeasurable.norm.aemeasurable.pow_const _).ennreal_ofReal
  have mp := measurable_factorEnvelope t.p_smooth
  have mq := measurable_factorEnvelope t.q_smooth
  have mb : Measurable (fun x => ENNReal.ofReal (S x)*factorEnvelope t.p (Real.log (fieldBracket (M x)))*
      factorEnvelope t.q (Real.log (S x))) := by unfold fieldBracket; fun_prop
  unfold FieldTest.totalBound maskedColumnMeasure
  rw [lintegral_withDensity_eq_lintegral_mul₀ md mb.aemeasurable,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  let z := s x
  have h : z.cost t b ≤ C*(χ' x)^2*S x*(P x)^2*(Q x)^2 := t.padded_cost b z.count_one hA hD
    z.field_zero z.count_zero z.mask_zero z.field_deriv z.count_deriv z.mask_deriv z.dominated
    z.mask_gradient z.field_gradient z.count_gradient
  have hs := zero_le_one.trans z.count_one
  change ENNReal.ofReal (z.cost t b*‖F x‖^2) ≤ ENNReal.ofReal C *
    (ENNReal.ofReal ((χ' x)^2*‖F x‖^2)*(ENNReal.ofReal (S x)*ENNReal.ofReal ((P x)^2)*ENNReal.ofReal ((Q x)^2)))
  rw [←ENNReal.ofReal_mul hs,←ENNReal.ofReal_mul (mul_nonneg hs (sq_nonneg _)),
    ←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),←ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

end ThermalCrystals.Ground.ColumnRegularity
