import ThermalCrystals.Ground.OneHoleNuclearSlot
import ThermalCrystals.Ground.OneHoleNuclearTraceInputs
import ThermalCrystals.Ground.SpectatorForm

/-! # All levels and both spins of a physical spectator column

No Gibbs weights are inserted. They would repeat the weights already
present in the column. The same local masses pay the shell gate and
the selected cut integral, even on different windows.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private lintegral_columnMeasure from ThermalCrystals.Ground.SpectatorForm
open private oneHoleNuclear_count_integrable from ThermalCrystals.Ground.OneHoleNuclearTraceInputs

variable {S : Lattice} {n : ℕ}

/-- Unweighted kinetic density. This admits a finite cover by small
patches without transporting the large-window count across the cover. -/
def oneHoleNuclear_gradient_density (U : Set Cell) (u : SpaceSpinL2 S n)
    (q : SectorConfig n) : ℝ :=
  ∑ i, U.indicator (fun _ => (1:ℝ)) (q i).1 *
    ∑ d, ‖hardySectorGradient S u i d q‖^2

theorem oneHoleNuclear_gradient_density_nonneg (U : Set Cell) (u : SpaceSpinL2 S n)
    (q : SectorConfig n) : 0 ≤ oneHoleNuclear_gradient_density U u q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem oneHoleNuclear_gradient_density_measurable {U : Set Cell} (hU : MeasurableSet U)
    (u : SpaceSpinL2 S n) : Measurable (oneHoleNuclear_gradient_density U u) := by
  unfold oneHoleNuclear_gradient_density
  refine Finset.measurable_sum _ fun i _ => ?_
  have hχ : Measurable (fun q : SectorConfig n => U.indicator (fun _ => (1 : ℝ)) (q i).1) :=
    (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))
  have hD : Measurable (fun q : SectorConfig n => ∑ d, ‖hardySectorGradient S u i d q‖^2) := by
    refine Finset.measurable_sum _ fun d _ => ?_
    exact (Lp.stronglyMeasurable (hardySectorGradient S u i d)).measurable.norm.pow_const 2
  exact hχ.mul hD

def oneHoleNuclear_gradient_sum (U : Set Cell) (z : ColumnSpace S n) : ℝ≥0∞ :=
  ∑' r, ∑ σ, ∫⁻ q, ENNReal.ofReal (oneHoleNuclear_gradient_density U
    (columnSlice z r σ) q) ∂fermionConfigMeasure S n

def oneHoleNuclear_count_sum (U : Set Cell) (z : ColumnSpace S n) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ p, (1 + taggedCount U p.2.2)^2 * ‖z p‖^2 ∂columnMeasure S n)

theorem oneHoleNuclear_count_sum_eq {U : Set Cell} (hU : MeasurableSet U) (z : ColumnSpace S n) :
    oneHoleNuclear_count_sum U z =
      ∑' r, ∑ σ, ∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q)^2 * ‖columnSlice z r σ q‖^2)
        ∂fermionConfigMeasure S n := by
  have hc : Measurable fun p : ColumnIndex n => (1 + taggedCount U p.2.2)^2 :=
    (((measurable_taggedCount hU).comp (measurable_snd.comp measurable_snd)).const_add 1).pow_const 2
  have hm : Measurable fun p : ColumnIndex n =>
      ENNReal.ofReal ((1 + taggedCount U p.2.2)^2 * ‖z p‖^2) :=
    (hc.mul ((Lp.stronglyMeasurable z).measurable.norm.pow_const 2)).ennreal_ofReal
  rw [oneHoleNuclear_count_sum, ofReal_integral_eq_lintegral_ofReal
    (oneHoleNuclear_count_integrable z hU 2)
    (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)), lintegral_columnMeasure hm]
  refine tsum_congr fun r => Finset.sum_congr rfl fun σ _ => lintegral_congr_ae ?_
  filter_upwards [columnSlice_ae z r σ] with q hq
  rw [hq]

theorem oneHoleNuclear_slice_budget {U : Set Cell} (hU : MeasurableSet U)
    (u : SpaceSpinL2 S n) :
    ENNReal.ofReal (oneHoleNuclear_local_cost U u) ≤
      (∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q)^2 * ‖u q‖^2) ∂fermionConfigMeasure S n) +
      ∫⁻ q, ENNReal.ofReal (oneHoleNuclear_gradient_density U u q) ∂fermionConfigMeasure S n := by
  unfold oneHoleNuclear_local_cost
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun i _ => oneHoleNuclear_slot_integrable hU u i)
    (ae_of_all _ fun q => Finset.sum_nonneg fun i _ => oneHoleNuclear_slot_nonneg U u i q),
    ← lintegral_add_right _ (oneHoleNuclear_gradient_density_measurable hU u).ennreal_ofReal]
  refine lintegral_mono fun q => ?_
  rw [oneHoleNuclear_slot_sum, ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (oneHoleNuclear_gradient_density_nonneg U u q)]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_right (by nlinarith [LocalBudget.taggedCount_nonneg U q] :
      taggedCount U q ≤ (1 + taggedCount U q)^2) (sq_nonneg _)) le_rfl)

theorem oneHoleNuclear_column_integrals {U : Set Cell} (hU : MeasurableSet U)
    (z : ColumnSpace S n) (F : ℕ → Fin 2 → ℝ≥0∞) (A : ℝ≥0∞)
    (hF : ∀ r σ, F r σ ≤ A * (
      (∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q)^2 * ‖columnSlice z r σ q‖^2)
        ∂fermionConfigMeasure S n) +
      ∫⁻ q, ENNReal.ofReal (oneHoleNuclear_gradient_density U (columnSlice z r σ) q)
        ∂fermionConfigMeasure S n)) :
    (∑' r, ∑ σ, F r σ) ≤ A * (oneHoleNuclear_count_sum U z + oneHoleNuclear_gradient_sum U z) := by
  rw [oneHoleNuclear_count_sum_eq hU, oneHoleNuclear_gradient_sum, ← ENNReal.tsum_add,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ => hF r σ

/-- Sum a common slice estimate without paying an extra multiplicity.
The quantity on the left can depend on the spin and ensemble level. -/
theorem oneHoleNuclear_column_budget {U : Set Cell} (hU : MeasurableSet U)
    (z : ColumnSpace S n) (F : ℕ → Fin 2 → ℝ≥0∞) (A : ℝ≥0∞)
    (hF : ∀ r σ, F r σ ≤ A * ENNReal.ofReal (oneHoleNuclear_local_cost U (columnSlice z r σ))) :
    (∑' r, ∑ σ, F r σ) ≤ A * (oneHoleNuclear_count_sum U z + oneHoleNuclear_gradient_sum U z) := by
  exact oneHoleNuclear_column_integrals hU z F A fun r σ => (hF r σ).trans
    (mul_le_mul' le_rfl (oneHoleNuclear_slice_budget hU _))

end ThermalCrystals.Ground
