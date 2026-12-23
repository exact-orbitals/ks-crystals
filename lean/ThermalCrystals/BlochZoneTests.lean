module

public import ThermalCrystals.GridRiemann
public import Mathlib.Topology.ExtendFrom

/-! A function that is uniformly continuous on the half-open Brillouin zone `[0, 1)³` is bounded.
-/

open MeasureTheory Set Filter Topology
@[expose] public noncomputable section
namespace ThermalCrystals.SpectralLimit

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

/-- A uniformly continuous function on the zone extends continuously to the closed cube, so it is
bounded above. -/
theorem bounded_zone_tests {f : (Fin 3 → ℝ) → ℝ} (hf : UniformContinuousOn f BZ) :
    ∃ C : ℝ, ∀ κ ∈ BZ, f κ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (α := ℝ)).bddAbove_image
    (extension_continuous hf)
  refine ⟨C, fun κ hκ ↦ ?_⟩
  rw [← extendFrom_extends hf.continuousOn κ hκ]
  exact hC (Set.mem_image_of_mem _ (subset_closed_cube hκ))

end ThermalCrystals.SpectralLimit
