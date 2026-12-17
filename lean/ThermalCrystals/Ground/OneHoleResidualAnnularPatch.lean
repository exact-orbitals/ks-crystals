import ThermalCrystals.Ground.OneHoleResidualAnnularRecover
import ThermalCrystals.Ground.GroundLocalBudgetKinetic

/-! # From weighted patch estimates to the frozen spectator window -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator GateKinetic Transport LocalBudget

/-- The same weighted integrand as in the local collar estimate. -/
def patchCost (S : Lattice) {n : ℕ} (U : Set Cell) (v : ColumnSpace S n) : ℝ≥0∞ :=
  ∑' k : ℕ, ∑ σ : Fin 2,
    ∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q) *
      ∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
        ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice v k σ) i d q‖ ^ 2)
      ∂fermionConfigMeasure S n

private theorem drop_count (S : Lattice) {n : ℕ} (U : Set Cell) (v : ColumnSpace S n) :
    columnKineticBudget S U v ≤ patchCost S U v := by
  unfold columnKineticBudget patchCost
  refine tsum_le_tsum fun k => Finset.sum_le_sum fun σ _ => ?_
  unfold kineticBudget
  refine lintegral_mono fun q => ?_
  have h (i : Fin n) : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (q i).1 *
      ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice v k σ) i d q‖ ^ 2 :=
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left
    (Finset.sum_nonneg fun i _ => h i) (le_add_of_nonneg_right (LocalBudget.taggedCount_nonneg U q))))
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => h i]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : (q i).1 ∈ U <;> simp [hi, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

private theorem swap_grid {ι : Type} [Fintype ι] (f : ℕ → ι → ℝ≥0∞) :
    (∑' k, ∑ j, f k j) = ∑ j, ∑' k, f k j := by
  simpa only [tsum_fintype] using (tsum_comm (f := f))

private theorem column_cover (S : Lattice) {n : ℕ} {ι : Type} [Fintype ι]
    (U : ι → Set Cell) (hU : ∀ j, MeasurableSet (U j))
    {V : Set Cell} (hV : V ⊆ ⋃ j, U j) (v : ColumnSpace S n) :
    columnKineticBudget S V v ≤ ∑ j, columnKineticBudget S (U j) v := by
  unfold columnKineticBudget
  rw [← swap_grid (fun k j => ∑ σ : Fin 2, kineticBudget S (U j) (columnSlice v k σ))]
  refine tsum_le_tsum fun k => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun σ _ => kineticBudget_le_sum S U hU hV (columnSlice v k σ)

/-- The uniform constant counts a fixed physical grid, independently of the
sector, the supercell, the state and the harmonic component. -/
theorem patch_cover (W b C : ℝ) (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Lattice) (n : ℕ) (c : Phys) (v : ColumnSpace S n),
      (∀ y : Phys, patchCost S (radialCoreBall S y b) v ≤ ENNReal.ofReal C) →
        columnKineticBudget S (radialCoreBall S c W) v ≤ ENNReal.ofReal K := by
  let J := Fin 3 → Fin (2 * ⌈W / (b/2)⌉₊ + 1)
  refine ⟨(Fintype.card J : ℝ) * C, by positivity, ?_⟩
  intro S n c v cap
  let y : J → Phys := fun j => c + budgetGrid (b/2) ⌈W / (b/2)⌉₊ j
  let U : J → Set Cell := fun j => radialCoreBall S (y j) b
  have cover : radialCoreBall S c W ⊆ ⋃ j, U j := by
    simpa only [show 2 * (b/2) = b by ring] using radialCoreBall_subset_grid S c W (half_pos hb)
  refine (column_cover S U (fun j => measurableSet_radialCoreBall S (y j) b) cover v).trans ?_
  calc
    _ ≤ ∑ _j : J, ENNReal.ofReal C :=
      Finset.sum_le_sum fun j _ => (drop_count S (U j) v).trans (cap (y j))
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]

end ThermalCrystals.Ground.AnnularResidual
