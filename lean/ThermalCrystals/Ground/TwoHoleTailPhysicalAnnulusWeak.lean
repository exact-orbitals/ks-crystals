import ThermalCrystals.Ground.TwoHoleTailWeakLimit
import ThermalCrystals.Ground.GenericAngularSupportedFibre

/-! Restrict only the outer variable when passing a shell estimate
through the retained weak limit. A pointwise fibre contraction then
takes the wider norm to the original output gate. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "volX" => (volume : Measure Phys)

private theorem shell_weak_norm {u : ℕ → H} {v : H} {C : ℝ}
    (weak : WeakTo u v) (bound : ∀ m, ‖u m‖^2 ≤ C) : ‖v‖^2 ≤ C := by
  have pos := (sq_nonneg ‖u 0‖).trans (bound 0)
  apply le_of_tendsto_sqrt (sq_nonneg _) pos weak.re_inner_tendsto
  intro m
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact (re_inner_le_norm (𝕜 := ℂ) (u m) v).trans
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (bound m)) (norm_nonneg _))

/-- In particular S can be the whole strict annulus. The test
multiplier is scalar on H, including when H is the full y space. -/
theorem physical_annulus_weak {S : Set Phys} (ms : MeasurableSet S)
    {u : ℕ → Lp H 2 volX} {v : Lp H 2 volX} {C : ℝ} (weak : WeakTo u v)
    (bound : ∀ m, (∫ x in S, ‖u m x‖^2) ≤ C) :
    (∫ x in S, ‖v x‖^2) ≤ C := by
  let ψ := S.indicator (fun _ : Phys => (1:ℂ))
  have mψ : MemLp ψ ∞ volX :=
    (memLp_top_const (μ := volX) (1:ℂ)).indicator ms.nullMeasurableSet
  let T : Lp H 2 volX →L[ℂ] Lp H 2 volX := scalarMul ψ mψ
  have read (w : Lp H 2 volX) : ‖T w‖^2 = ∫ x in S, ‖w x‖^2 := by
    rw [← DifferenceQuotientLimit.integral_norm_sq, ← integral_indicator ms]
    apply integral_congr_ae
    filter_upwards [scalarMul_ae ψ mψ w] with x hx
    change ‖scalarMul ψ mψ w x‖^2 = S.indicator (fun z => ‖w z‖^2) x
    rw [hx]
    by_cases h : x ∈ S
    · simp only [ψ, indicator_of_mem h, one_smul]
    · simp only [ψ, indicator_of_notMem h, zero_smul, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [← read v]
  apply shell_weak_norm (weak.map T)
  intro m
  rw [read]
  exact bound m

/-- Comparison after taking the angular tail. No commutation
through a derivative and no inverse for either gate is required. -/
theorem physical_annulus_gate (S : Set Phys) (J W : H →L[ℂ] H)
    (contract : ∀ z, ‖J z‖ ≤ ‖W z‖) (v : Lp H 2 volX) :
    (∫ x in S, ‖J.compLp v x‖^2) ≤ ∫ x in S, ‖W.compLp v x‖^2 := by
  have hi (w : Lp H 2 volX) : IntegrableOn (fun x => ‖w x‖^2) S volX :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)).integrableOn
  apply setIntegral_mono_ae (hi (J.compLp v)) (hi (W.compLp v))
  filter_upwards [J.coeFn_compLp v, W.coeFn_compLp v] with x hj hw
  change ‖J.compLp v x‖^2 ≤ ‖W.compLp v x‖^2
  rw [hj, hw]
  exact pow_le_pow_left₀ (norm_nonneg _) (contract _) 2

end ThermalCrystals.Ground.ColumnEngine
