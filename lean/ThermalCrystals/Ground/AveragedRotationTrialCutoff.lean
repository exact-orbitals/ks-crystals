module

public import ThermalCrystals.Ground.OneHoleTraceCount
public import ThermalCrystals.Ground.OneHoleFormTrace
public import ThermalCrystals.Ground.ColumnWithHoleForm

/-! # Normalized cut-off columns -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport FieldWeightedJets

/-- A bounded cutoff equal to one on an event of mass at least one half gives a nonzero column,
whose normalization is the cutoff divided by a norm times the original column. -/
theorem normalized_trial_of_half_mass {S : Lattice} {n : ℕ} (w : ColumnSpace S n)
    (b : ColumnIndex n → ℝ) (hb : Measurable b) (hRange : ∀ p, 0 ≤ b p ∧ b p ≤ 1)
    (A : Set (ColumnIndex n)) (hA : MeasurableSet A) (hOne : ∀ p ∈ A, b p = 1)
    (hGood : ENNReal.ofReal (1 / 2 : ℝ) ≤ ∫⁻ p in A, ‖w p‖ₑ ^ 2 ∂columnMeasure S n) :
    let u := spectatorMul S n b w
    (1 / 2 : ℝ) ≤ ‖u‖ ^ 2 ∧ ‖normalizeColumn u‖ = 1 ∧
      ∀ᵐ p ∂columnMeasure S n, |b p| ≤ 1 ∧
        normalizeColumn u p = (b p / ‖u‖) • w p := by
  intro u
  have hb₁ (p : ColumnIndex n) : |b p| ≤ 1 := by
    rw [abs_of_nonneg (hRange p).1]
    exact (hRange p).2
  have hCut : (∫⁻ p in A, ‖w p‖ₑ ^ 2 ∂columnMeasure S n) ≤ ‖u‖ₑ ^ 2 := by
    rw [← lintegral_indicator hA]
    change _ ≤ ‖spectatorMul S n b w‖ₑ ^ 2
    rw [enorm_sq_spectatorMul b hb hb₁ w]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ A
    · simp [indicator_of_mem hp, hOne p hp]
    · simp [indicator_of_notMem hp]
  have hNorm := hGood.trans hCut
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hNorm
  have hHalf : (1 / 2 : ℝ) ≤ ‖u‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hNorm
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hHalf
    norm_num at hHalf
  refine ⟨hHalf, norm_normalizeColumn hu, ?_⟩
  filter_upwards [Lp.coeFn_smul (‖u‖⁻¹ : ℝ) u, spectatorMul_coe hb hb₁ w] with p hp hmul
  refine ⟨hb₁ p, ?_⟩
  change (‖u‖⁻¹ • u : ColumnSpace S n) p = (b p / ‖u‖) • w p
  change (‖u‖⁻¹ • u : ColumnSpace S n) p = (‖u‖⁻¹ : ℝ) • u p at hp
  change u p = (b p : ℂ) * w p at hmul
  rw [hp, hmul, ← Complex.real_smul, smul_smul]
  rw [div_eq_inv_mul]

/-- The same for the cutoff `χ (F / T)`, when the event `F ≤ T` has mass at least one half. -/
theorem normalized_field_cutoff_trial {S : Lattice} {n : ℕ} (w : ColumnSpace S n)
    (F : ColumnIndex n → ℝ) (hF : Measurable F) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) (hOne : ∀ s ≤ 1, χ s = 1)
    {T : ℝ} (hT : 0 < T)
    (hGood : ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ p in {p | F p ≤ T}, ‖w p‖ₑ ^ 2 ∂columnMeasure S n) :
    let b := fun p => χ (F p / T)
    let u := spectatorMul S n b w
    (1 / 2 : ℝ) ≤ ‖u‖ ^ 2 ∧ ‖normalizeColumn u‖ = 1 ∧
      ∀ᵐ p ∂columnMeasure S n, |b p| ≤ 1 ∧
        normalizeColumn u p = (b p / ‖u‖) • w p := by
  intro b u
  exact normalized_trial_of_half_mass w b (hχ.comp (hF.div_const T))
    (fun _ => hRange _) {p | F p ≤ T} (measurableSet_le hF measurable_const)
    (fun p hp => hOne _ ((div_le_iff₀ hT).mpr (by simpa using hp))) hGood

end ThermalCrystals.Ground.AveragedRotation
