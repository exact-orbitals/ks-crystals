import ThermalCrystals.ContinuumTargetDirect
import ThermalCrystals.ContinuumTargetRepresented
import ThermalCrystals.ContinuumTargetMeshEstimate
import ThermalCrystals.ContinuumTargetOrbitalGrid

/-! The positive H² prescribed-density inverse at fixed positive temperature
on the physical Brillouin zone. Sampling a specified forward state transfers
the quantitative a priori estimate to the same continuum potential. -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell
local notation "R" => C(Cell,ℝ)

/-- A single L² potential radius works for every exact continuum
representation of every target in the prescribed positive bounded H² class.
The selected sampling order may vary with the potential. -/
theorem uniform_represented_bound (L : Lattice) {β m M K : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ P ≥ (0:ℝ), ∀ {v : V} {d : R} {g : V}, BlochFDRep L β 0 v d →
      IsLaplacian L d g → (∀ x, m ≤ d x ∧ d x ≤ M) → ‖g‖ ≤ K → ‖v‖ ≤ P := by
  obtain ⟨P,hP,bound⟩ := uniform_represented_mesh_bound L (K:=K+1) hβ (half_pos hm) (show 0 < M+1 by linarith)
  refine ⟨P,hP,?_⟩
  intro v d g B hLap box hg
  let f := forwardFields L hβ 0 v
  let u (G : ℕ) := selectedGridFields L hβ 0 G v
  have hd : f.1 = d := represented_density_eq hβ B
  have lap : IsLaplacian L f.1 (orbitalLaplacianCLM v f) :=
    zone_orbital_laplacian (μ:=0) hβ (forwardBasis L hβ 0 v)
  rw [hd] at lap
  have heq : orbitalLaplacianCLM v f = g := by
    apply Lp.ext
    exact Hydrodynamic.eq_ae_of_mode lap.2.1 hLap.2.1 (fun n => (lap.2.2 n).trans (hLap.2.2 n).symm)
  have lim : Tendsto u atTop (𝓝 f) := selected_grid_fields_tendsto L hβ 0 v
  have dr : Tendsto (fun G => (u G).1) atTop (𝓝 d) := hd ▸ continuous_fst.continuousAt.tendsto.comp lim
  have dl : Tendsto (fun G => orbitalLaplacianCLM v (u G)) atTop (𝓝 g) :=
    heq ▸ (orbitalLaplacianCLM v).continuous.continuousAt.tendsto.comp lim
  obtain ⟨G,hG,hBox,hNorm⟩ := (eventually_sample_bounds hm box hg dr dl).exists
  exact bound (selectedGridRep L hβ 0 hG v) hG (selected_grid_laplacian L hβ 0 hG v) hBox hNorm

/-- Every positive prescribed continuous density with an L² distributional
lattice Laplacian has a common real local L² potential at the given
temperature. The Bloch representation includes the physical integrated
density identity. -/
theorem direct_continuum_inverse (L : Lattice) {β : ℝ} (hβ : 0 < β) (d : R) (g : V)
    (hLap : IsLaplacian L d g) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ d x) :
    ∃ v : V, Nonempty (BlochFDRep L β 0 v d) := by
  let d₀ := freeDensity L β 0
  have hd₀ : 0 < d₀ := freeDensity_pos L hβ 0
  have box (x : Cell) : m ≤ d x ∧ d x ≤ ‖d‖ := ⟨floor x,(le_abs_self _).trans (d.norm_coe_le_norm x)⟩
  obtain ⟨P,hP,bound⟩ := uniform_represented_bound L (K:=‖g‖) hβ (lt_min hm hd₀)
    (hd₀.trans_le (le_max_right ‖d‖ d₀))
  apply inverse_of_exact_target_bound L hβ d g hLap hP
  intro s hs v hB
  obtain ⟨B⟩ := hB
  apply bound B (targetPath_laplacian hLap d₀ s) (targetPath_box box hs)
  rw [norm_smul,Real.norm_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg g) hs.2

end ThermalCrystals.ContinuumTarget
