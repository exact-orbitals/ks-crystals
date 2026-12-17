import ThermalCrystals.Ground.TwoHoleShellRatesTriangularHardy

/-! # Shell rates: the weighted Hardy bound for every word of a radial jet -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates

private theorem real_bound' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hp : ∀ x, 0 ≤ f x) {C : ℝ≥0∞} (hc : C ≠ ⊤) {B : ℝ}
    (hB : 0 ≤ B) (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ C * ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C.toReal * B := by
  have hi : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).2
    (h.trans_lt (ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top))⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal (integral_nonneg hp)] at hh

/-- Weighted Hardy bound for each word of length at least one of a radial order-`(d+3)` jet in
dimension `2d+3`. Length one uses the radial top-gradient estimate, longer words iterated Hardy. -/
theorem word_hardy (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (K : List (Fin (2 * d + 3)) → EuclideanSpace ℝ (Fin (2 * d + 3)) → H) (V : ℝ → H) (E : ℝ),
      IsHilbertSobolevJet (d + 3) K → (K [] =ᵐ[volume] fun x => V ‖x‖) →
      (∀ q w, q + w.length ≤ d + 3 → hardyJetIntegral K q w ≤ E) →
      ∀ v : List (Fin (2 * d + 3)), 1 ≤ v.length → v.length ≤ d + 3 →
        Integrable (fun x => ‖K v x‖ ^ 2 * hardyWeight (d + 3) v.length x) ∧
        ∫ x, ‖K v x‖ ^ 2 * hardyWeight (d + 3) v.length x ≤ C * E := by
  let C1 := (4 * hardyIterationConstant (2 * d + 3) (d + 1)).toReal
  let C2 := ∑ q ∈ Finset.range (d + 2), (hardyIterationConstant (2 * d + 3) q).toReal
  refine ⟨C1 + C2, add_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg), ?_⟩
  intro H _ _ _ K V E hK hV hE v hv1 hvp
  have hE0 : 0 ≤ E := (hardyJetIntegral_nonneg K 0 []).trans (hE 0 [] (by simp))
  have hC1 : 0 ≤ C1 := ENNReal.toReal_nonneg
  have hC2 : ∀ q ∈ Finset.range (d + 2), (hardyIterationConstant (2 * d + 3) q).toReal ≤ C2 :=
    fun q hq => Finset.single_le_sum (f := fun q => (hardyIterationConstant (2 * d + 3) q).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) hq
  have hC2' : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have meas : AEStronglyMeasurable (fun x => ‖K v x‖ ^ 2 * hardyWeight (d + 3) v.length x) volume :=
    ((hK.memLp v hvp).aestronglyMeasurable.norm.pow 2).mul
      (measurable_norm.pow_const _).aestronglyMeasurable
  have nonneg : ∀ x, 0 ≤ ‖K v x‖ ^ 2 * hardyWeight (d + 3) v.length x :=
    fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  rcases Nat.lt_or_ge v.length 2 with h1 | h2
  · -- a single coordinate: the radial top-gradient Hardy estimate
    obtain ⟨j, rfl⟩ : ∃ j, v = [j] := by
      match v, hv1, h1 with
      | [j], _, _ => exact ⟨j, rfl⟩
    have top := hilbert_hardy_gradient_top_radial d hK hV
    rw [hK.energy_eq_ofReal (d + 3) [] (by simp)] at top
    have hw : ∀ x : EuclideanSpace ℝ (Fin (2 * d + 3)),
        hardyWeight (d + 3) [j].length x = ‖x‖ ^ (-(2 * ((d : ℝ) + 2))) := by
      intro x
      simp only [hardyWeight, List.length_singleton]
      congr 2
      push_cast [show d + 3 - 1 = d + 2 by omega]
      ring
    have le : (∫⁻ x, ENNReal.ofReal (‖K [j] x‖ ^ 2 * hardyWeight (d + 3) [j].length x)) ≤
        (4 * hardyIterationConstant (2 * d + 3) (d + 1)) * ENNReal.ofReal E := by
      refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) (top.trans ?_)
      · rw [hw]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ‖K [i] x‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)) (Real.rpow_nonneg (norm_nonneg _) _)
      · gcongr
        exact hE (d + 3) [] (by simp)
    obtain ⟨hi, hb⟩ := real_bound' meas nonneg
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hardyIterationConstant_ne_top _ _)) hE0 le
    exact ⟨hi, hb.trans (by nlinarith)⟩
  · -- longer words: iterated Hardy on the component jet
    set q := d + 3 - v.length with hq
    have hJ' : IsHilbertSobolevJet q (fun z => K (z ++ v)) :=
      hK.from_component v (by omega)
    obtain ⟨hi, hb⟩ := hilbert_hardy_iterate_integral hJ' (by omega)
    have happ := hardyJetIntegral_append K v q []
    simp only [List.nil_append] at happ hi hb
    rw [happ] at hb
    have hqr : q ∈ Finset.range (d + 2) := Finset.mem_range.mpr (by omega)
    refine ⟨hi, hb.trans ?_⟩
    have := hE q v (by omega)
    calc (hardyIterationConstant (2 * d + 3) q).toReal * hardyJetIntegral K q v
        ≤ C2 * E := mul_le_mul (hC2 q hqr) this (hardyJetIntegral_nonneg _ _ _) hC2'
      _ ≤ (C1 + C2) * E := by nlinarith

end ThermalCrystals.Ground.ShellRates
