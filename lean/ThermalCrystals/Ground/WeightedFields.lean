module

public import ThermalCrystals.Ground.WeightedClass

/-! # Homogeneous and smooth multipliers on the weighted classes -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

/-- A function that is homogeneous of degree `a` in the first tag raises the order of vanishing by
`a`. The constant does not depend on the chart or on the space of values. -/
theorem exists_homogeneous_bound.{u} {g : Phys → ℝ} (smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {0}ᶜ) {a : ℤ}
    (hom : ∀ t : ℝ, 0 < t → ∀ x, x ≠ 0 → g (t • x) = t ^ a * g x) (p s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ρ σ : ℝ} {q : ℤ} {B : ℝ} {f : Euclid 6 → H}, Weighted ρ σ q p s B f →
        Weighted ρ σ (q + a) p s (C * B) fun z => g (tagX z) • f z := by
  obtain ⟨m, value, cont, deriv, zero, size⟩ := exists_homogeneous_family tagX smooth hom
  choose D hD₀ hD using size
  set E : ℝ := ∑ k ∈ Finset.range (p + 1), D k with hE
  have hE₀ : 0 ≤ E := Finset.sum_nonneg fun k _ => hD₀ k
  refine ⟨2 ^ (p + s) * E, by positivity, ?_⟩
  intro H _ _ _ ρ σ q B f h
  have := h.field (m := fun c z => m c z • ContinuousLinearMap.id ℝ H) (a := a) hE₀
    (fun c _ => ((cont c).mono inter_subset_right).smul continuousOn_const)
    (fun i c _ z hz => (deriv i c z hz.2).smul_const (ContinuousLinearMap.id ℝ H))
    fun c hc z hz => ?_
  · rw [← mul_assoc] at this
    refine this.congr (.of_forall fun z hz => ?_)
    rw [value z hz.2, smul_apply, ContinuousLinearMap.id_apply]
  have pos := norm_tagX_pos hz
  have weight := zpow_nonneg pos.le (a - (orderX c : ℤ))
  have id : ‖m c z • ContinuousLinearMap.id ℝ H‖ ≤ |m c z| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  refine id.trans ?_
  by_cases hy : orderY c = 0
  · have card : c.card = orderX c := by rw [← orderX_add_orderY, hy, add_zero]
    refine (hD (orderX c) c card z hz.2).trans (mul_le_mul_of_nonneg_right ?_ weight)
    exact Finset.single_le_sum (f := D) (fun k _ => hD₀ k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc.1))
  · obtain ⟨k, b, rfl⟩ := exists_letterY hy
    rw [zero _ (letterY k) (Multiset.mem_cons_self _ _) (tagX_single_letterY k) z hz.2, abs_zero]
    exact mul_nonneg hE₀ weight

/-- A smooth field preserves the order of vanishing. -/
theorem Weighted.smooth {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {ρ σ B C : ℝ} {q : ℤ}
    {p s N : ℕ} {f : Euclid 6 → H} (h : Weighted ρ σ q p s B f) (hρ : ρ ≤ 1)
    {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] V} (hC : 0 ≤ C)
    (hm : SmoothFamily (tagBall ρ σ) N C m) (hN : p + s ≤ N) :
    Weighted ρ σ q p s (2 ^ (p + s) * (C * B)) fun z => m 0 z (f z) := by
  have card {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p s) : c.card ≤ N := by
    rw [← orderX_add_orderY]
    exact (add_le_add hc.1 hc.2).trans hN
  have := h.field (a := 0) hC (fun c hc => (hm.cont c (card hc)).mono inter_subset_left)
    (fun i c hc z hz => hm.deriv i c (by
      have := card hc
      rw [Multiset.card_cons] at this
      omega) z hz.1) fun c hc z hz => ?_
  · rwa [add_zero] at this
  have pos := norm_tagX_pos hz
  refine (hm.bound c (card hc) z hz.1).trans (le_mul_of_one_le_right hC ?_)
  exact one_le_zpow_of_nonpos₀ pos (hz.1.1.le.trans hρ) (by omega)

end ThermalCrystals.Ground.LiftRegularity
