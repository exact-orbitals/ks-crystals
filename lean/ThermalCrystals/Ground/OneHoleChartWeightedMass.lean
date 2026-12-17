import ThermalCrystals.Ground.OneHoleCenteredFieldComparison
import ThermalCrystals.Ground.OneHoleChartMassReduction
import ThermalCrystals.Ground.OneHoleP4ChartPatch

/-! The centered same-smear comparison pays the restored field powers in Lemma W. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- The frozen one-hole weighted chart mass, with every field power provided by
the centered neutral-patch moment and every count power by the mixed mass reduction. -/
theorem oneHole_chart_weighted_mass : oneHole_chart_weighted_mass_statement := by
  apply oneHole_chart_weighted_mass_of_pure_field
  intro Λ M c ρ_c Z δ _hc hδ _A
  obtain ⟨η, δ_sm, ρ, b, _, hη, hsm, hsep, hρsm, hb, _, _, _, hfit, _, _⟩ :=
    oneHole_ground_patch_energy_first_moment M hδ (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨D, hD, hcmp⟩ := oneHole_centered_field_sq_le_neutral_patch M η hη hsm hsep hρsm b
  refine ⟨b, ρ, η, hb, hη, hfit, ?_⟩
  intro a _ha R
  obtain ⟨C, hC, L, hchart⟩ := oneHole_even_independent_chart a M η hη hsm hsep hρsm b R
  refine ⟨D ^ a * C, L, mul_nonneg (pow_nonneg hD _) hC, ?_⟩
  intro l hl hL E S n mask
  let W (p : ColumnIndex n) : ℝ := 1 + WardShell.fieldEnergy (closedBall 0 b)
    (fullSmearChart E.cell η (tagJoin (particles_succ M hl) ((cellPoint S c, p.2.1), p.2.2))
      (toCoord S c))
  have power (p : ColumnIndex n) :
      ENNReal.ofReal (E.oneHoleFieldFn η c b (fun i => (p.2.2 i).1) ^ (2 * a)) ≤
        ENNReal.ofReal (D ^ a) * ENNReal.ofReal (W p ^ a) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hD a), ← mul_pow, pow_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sq_nonneg _) (hcmp l hl E c p) a)
  calc
    _ ≤ ∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        ENNReal.ofReal (D ^ a) * (ENNReal.ofReal (W p ^ a) *
        ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2)) ∂columnMeasure S n := by
      refine lintegral_mono fun x => lintegral_mono fun p => ?_
      rw [← mul_assoc]
      exact mul_le_mul' (power p) le_rfl
    _ ≤ _ := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [ENNReal.ofReal_mul (pow_nonneg hD a)]
      exact mul_le_mul' le_rfl (hchart l hl hL E c c (δ / (l : ℝ)))

end ThermalCrystals.Ground
