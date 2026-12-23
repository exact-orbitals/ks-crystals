module

public import ThermalCrystals.FermionSector

/-! The number of electrons in a set, as a function of the configuration. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.Interacting

/-- The number of electrons of the configuration `x` that lie in `U`. -/
def electronCount {N : ℕ} (U : Set Cell) (x : SectorConfig N) : ℝ := by
  classical exact ((Finset.univ.filter fun i => (x i).1 ∈ U).card : ℝ)

section Values

variable {N : ℕ}

theorem electronCount_eq_sum (U : Set Cell) (x : SectorConfig N) :
    electronCount U x = ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i).1 := by
  classical
  simp [electronCount, Set.indicator, Finset.sum_boole]

theorem measurable_electronCount {U : Set Cell} (hU : MeasurableSet U) :
    Measurable (electronCount (N := N) U) := by
  rw [show electronCount (N := N) U = _ from funext (electronCount_eq_sum U)]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))

theorem electronCount_nonneg (U : Set Cell) (x : SectorConfig N) : 0 ≤ electronCount U x := by
  rw [electronCount_eq_sum]
  exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem electronCount_le_card (U : Set Cell) (x : SectorConfig N) : electronCount U x ≤ N := by
  classical
  unfold electronCount
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)

theorem electronCount_le (U : Set Cell) (x : SectorConfig N) :
    0 ≤ electronCount U x ∧ electronCount U x ≤ N :=
  ⟨electronCount_nonneg U x, electronCount_le_card U x⟩

theorem electronCount_mono {U V : Set Cell} (h : U ⊆ V) (x : SectorConfig N) :
    electronCount U x ≤ electronCount V x := by
  rw [electronCount_eq_sum, electronCount_eq_sum]
  exact Finset.sum_le_sum fun i _ =>
    indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

/-- The number of electrons in a region does not depend on their order. -/
theorem electronCount_perm (U : Set Cell) (x : SectorConfig N) (σ : Equiv.Perm (Fin N)) :
    electronCount U (x ∘ σ) = electronCount U x := by
  rw [electronCount_eq_sum, electronCount_eq_sum]
  exact Equiv.sum_comp σ (fun i => U.indicator (fun _ => (1 : ℝ)) (x i).1)

theorem exists_mem_of_electronCount_ne_zero {U : Set Cell} {x : SectorConfig N}
    (h : electronCount U x ≠ 0) : ∃ i, (x i).1 ∈ U := by
  rw [electronCount_eq_sum] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, by_contra fun h' => hi (indicator_of_notMem h' _)⟩

theorem notMem_of_electronCount_eq_zero {U : Set Cell} {x : SectorConfig N}
    (h : electronCount U x = 0) (i : Fin N) : (x i).1 ∉ U := by
  rw [electronCount_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _] at h
  simpa using h i (Finset.mem_univ i)

end Values

end ThermalCrystals.Interacting
