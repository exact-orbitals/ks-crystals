import ThermalCrystals.GridRiemann
import Mathlib.Topology.ExtendFrom

/-! Uniform continuity on the half-open zone controls its grid sums without
imposing any values on eigenbases assigned to the opposite faces. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace ThermalCrystals.Passage

private theorem extension_continuous {f : (Fin 3 → ℝ) → ℝ} (hf : UniformContinuousOn f BZ) :
    ContinuousOn (extendFrom BZ f) (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) := by
  have he : closure BZ = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    simp only [BZ, closure_pi_set, closure_Ico (zero_ne_one : (0:ℝ) ≠ 1)]
  apply continuousOn_extendFrom he.ge
  intro x hx
  have : (𝓝[BZ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (he.ge hx)
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  apply hf.mono_left
  refine le_inf (cauchy_nhds.mono (nhdsWithin_le_nhds (s := BZ) (a := x))).2 ?_
  rw [← Filter.prod_principal_principal]
  exact Filter.prod_mono inf_le_right inf_le_right

private theorem subset_closed_cube :
    BZ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) :=
  fun _ hκ i _ => ⟨(hκ i (Set.mem_univ i)).1, (hκ i (Set.mem_univ i)).2.le⟩

theorem bounded_zone_tests {f : (Fin 3 → ℝ) → ℝ} (hf : UniformContinuousOn f BZ) :
    ∃ C : ℝ, ∀ κ ∈ BZ, f κ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (α := ℝ)).bddAbove_image
    (extension_continuous hf)
  refine ⟨C, fun κ hκ ↦ ?_⟩
  rw [← extendFrom_extends hf.continuousOn κ hκ]
  exact hC (Set.mem_image_of_mem _ (subset_closed_cube hκ))

theorem tendsto_zone_grid_tests {f : (Fin 3 → ℝ) → ℝ} (hf : UniformContinuousOn f BZ) :
    Tendsto (fun G : ℕ => ((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G, f (gridPoint G j))
      atTop (𝓝 (∫ κ in BZ, f κ)) := by
  have he := extendFrom_extends hf.continuousOn
  have hi : ∫ κ in BZ, extendFrom BZ f κ = ∫ κ in BZ, f κ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_BZ] with κ hκ using he κ hκ
  have h := tendsto_grid_avg (extension_continuous hf)
  rw [hi] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with G hG
  simp only [fun j => he (gridPoint G j) (gridPoint_mem_BZ hG j)]

end ThermalCrystals.Passage
