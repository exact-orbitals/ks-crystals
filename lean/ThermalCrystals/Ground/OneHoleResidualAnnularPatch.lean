module

public import ThermalCrystals.Ground.OneHoleResidualAnnularRecover
public import ThermalCrystals.Ground.LocalKineticEnergy

/-! Uniform weighted kinetic bounds on fixed-radius patches extend to the window of the spectators
by a finite ball cover. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.AnnularResidual

open Interacting Spectator SmoothMultiplier Transport LocalEnergy

/-- The count-weighted kinetic integrand of the localized spectator column. -/
def weightedKineticEnergy (S : Lattice) {n : ℕ} (U : Set Cell) (v : ColumnSpace S n) : ℝ≥0∞ :=
  ∑' k : ℕ, ∑ σ : Fin 2,
    ∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) *
      ∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice v k σ) i d q‖ ^ 2)
      ∂fermionConfigMeasure S n

private theorem drop_count (S : Lattice) {n : ℕ} (U : Set Cell) (v : ColumnSpace S n) :
    columnKinetic S U v ≤ weightedKineticEnergy S U v := by
  unfold columnKinetic weightedKineticEnergy
  refine tsum_le_tsum fun k => Finset.sum_le_sum fun σ _ => ?_
  unfold localKinetic
  refine lintegral_mono fun q => ?_
  have h (i : Fin n) : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (q i).1 *
      ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice v k σ) i d q‖ ^ 2 :=
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left
    (Finset.sum_nonneg fun i _ => h i) (le_add_of_nonneg_right (electronCount_nonneg U q))))
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => h i]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : (q i).1 ∈ U <;> simp [hi, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

private theorem swap_grid {ι : Type} [Fintype ι] (f : ℕ → ι → ℝ≥0∞) :
    (∑' k, ∑ j, f k j) = ∑ j, ∑' k, f k j := by
  simpa only [tsum_fintype] using (tsum_comm (f := f))

private theorem column_cover (S : Lattice) {n : ℕ} {ι : Type} [Fintype ι]
    (U : ι → Set Cell) (hU : ∀ j, MeasurableSet (U j))
    {V : Set Cell} (hV : V ⊆ ⋃ j, U j) (v : ColumnSpace S n) :
    columnKinetic S V v ≤ ∑ j, columnKinetic S (U j) v := by
  unfold columnKinetic
  rw [← swap_grid (fun k j => ∑ σ : Fin 2, localKinetic S (U j) (columnSlice v k σ))]
  refine tsum_le_tsum fun k => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun σ _ => localKinetic_le_sum S U hU hV (columnSlice v k σ)

/-- Bounds on all patches of radius `b` give the kinetic energy on a ball of any radius,
with the number of patches in a cover as the factor. -/
theorem columnKinetic_le_grid {S : Lattice} {n : ℕ} {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (v : ColumnSpace S n)
    (cap : ∀ y : Phys, weightedKineticEnergy S (torusBall S y b) v ≤ ENNReal.ofReal C)
    (c : Phys) (W : ℝ) :
    columnKinetic S (torusBall S c W) v ≤
      ENNReal.ofReal ((Fintype.card (Fin 3 → Fin (2 * ⌈W / (b/2)⌉₊ + 1)) : ℝ) * C) := by
  let J := Fin 3 → Fin (2 * ⌈W / (b/2)⌉₊ + 1)
  let U : J → Set Cell := fun j => torusBall S (c + integerGrid (b/2) ⌈W / (b/2)⌉₊ j) b
  have cover : torusBall S c W ⊆ ⋃ j, U j := by
    simpa only [show 2 * (b/2) = b by ring] using torusBall_subset_grid S c W (half_pos hb)
  refine (column_cover S U (fun j => measurableSet_radialCoreBall S _ b) cover v).trans ?_
  calc
    _ ≤ ∑ _j : J, ENNReal.ofReal C :=
      Finset.sum_le_sum fun j _ => (drop_count S (U j) v).trans (cap _)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]

end ThermalCrystals.Ground.AnnularResidual
