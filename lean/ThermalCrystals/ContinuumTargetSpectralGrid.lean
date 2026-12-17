import ThermalCrystals.ContinuumTargetSpectralMap
import ThermalCrystals.ContinuumTargetSpectralCubature

/-! Mesh observations of the same selected forward state converge strongly
to the direct continuum physical fields at each fixed local potential. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell

def physicalGridField {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Lattice)
    (G : ℕ) (f : BZ → Y) : Y :=
  L.vol⁻¹ • zoneGridAverage G f

def selectedGridFields (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (G : ℕ) (v : V) : ForwardFieldSpace :=
  let E := forwardBasis L hβ μ v
  (physicalGridField L G (fun k => densityFibre (E k) β μ),
    physicalGridField L G (fun k => energyFibre (E k) β μ),
    physicalGridField L G (fun k => kineticFibre (E k) β μ))

/-- The physical density, signed energy and kinetic density on all Γ meshes
converge in C×C×L² to the selected physical continuum forward state. -/
theorem selected_grid_fields_tendsto (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) :
    Tendsto (fun G => selectedGridFields L hβ μ G v) atTop (𝓝 (forwardFields L hβ μ v)) := by
  let E := forwardBasis L hβ μ v
  obtain ⟨C,hC⟩ := fibre_fields_ball L hβ μ (norm_nonneg v)
  obtain ⟨D,hD⟩ := kineticFibre_ball L hβ μ (norm_nonneg v)
  have bound k := hC (Lp.memLp v) (show lpNorm (v : Cell → ℝ) 2 μcell ≤ ‖v‖ from le_rfl) k (E k)
  have hf := continuous_fibre_fields (μ:=μ) hβ (Lp.memLp v) E
  have r := (zoneGridAverage_tendsto hf.1 (fun k => (bound k).1)).const_smul L.vol⁻¹
  have e := (zoneGridAverage_tendsto hf.2 (fun k => (bound k).2)).const_smul L.vol⁻¹
  have t := (zoneGridAverage_tendsto (continuous_kinetic_fibre (μ:=μ) hβ v E)
    (fun k => hD v le_rfl k (E k))).const_smul L.vol⁻¹
  exact r.prodMk_nhds (e.prodMk_nhds t)

/-- The selected nodes realize a genuine finite forward Bloch representation
with the original spin-two occupations and the same continuum local potential. -/
def selectedGridRep (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) {G : ℕ} (hG : 0 < G) (v : V) :
    GridFDRep L β μ v (selectedGridFields L hβ μ G v).1 G where
  E := (forwardBlochRep L hβ μ v).E
  summable := fun j => (forwardBlochRep L hβ μ v).summable _ (gridPoint_mem_BZ hG j)
  density := by
    let node (j : Fin 3 → Fin G) : BZ := ⟨gridPoint G j,gridPoint_mem_BZ hG j⟩
    let E := forwardBasis L hβ μ v
    filter_upwards [ae_all_iff.mpr (fun j => (fibre_fields_ae (μ:=μ) hβ (Lp.memLp v) (node j) (E (node j))).1)] with x hx
    change L.vol*(L.vol⁻¹ • zoneGridAverage G (fun k => densityFibre (E k) β μ) : C(Cell,ℝ)) x = _
    rw [zoneGridAverage_pos hG]
    simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul]
    rw [←mul_assoc,mul_inv_cancel₀ (vol_pos L).ne',one_mul]
    exact congrArg (((G:ℝ)^3)⁻¹*·) (Finset.sum_congr rfl fun j _ => hx j)

end ThermalCrystals.ContinuumTarget
