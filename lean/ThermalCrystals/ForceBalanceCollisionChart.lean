module

public import ThermalCrystals.TagFibreChart
public import ThermalCrystals.CountChartProfile
public import ThermalCrystals.CubePartition
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.EuclideanCalculus

/-! # The relative position of two electrons in a chart -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ForceBalance

/-- The chart position and the projection to the unit cell are inverse to each other. -/
theorem chart_relative_inverse (S : Lattice) (b : Fin 3 → ℝ) :
    (∀ y ∈ hardyChartRegion S b, chartLift S b (greenProjection S y)=y) ∧
    ∀ θ, greenProjection S (chartLift S b θ)=θ := by
  let e := UnitAddTorus.measurableEquivPiIoc b
  constructor
  · rintro y ⟨v,hv,rfl⟩
    have eqn : greenProjection S (fromCoord S v)=e.symm ⟨v,hv⟩ := by
      change toCell (toCoord S (fromCoord S v))=toCell v
      rw [toCoord_fromCoord]
    rw [eqn]
    exact congrArg (fun z => fromCoord S z.val) (e.apply_symm_apply ⟨v,hv⟩)
  · intro θ
    calc
      _ = e.symm (e θ) := by
        change toCell (toCoord S (fromCoord S (e θ).val))=toCell (e θ).val
        rw [toCoord_fromCoord]
      _ = _ := e.symm_apply_apply _

/-- The sum over the lattice translates of a function supported in the chart region is the
function of the chart position. -/
theorem periodized_chart_value (S : Lattice) (b : Fin 3 → ℝ) {f : Phys → ℝ}
    (supp : tsupport f ⊆ hardyChartRegion S b) (θ : Cell) :
    periodizedSmear S f θ = f (chartLift S b θ) := by
  have inv := chart_relative_inverse S b
  have mem : θ ∈ greenProjection S '' hardyChartRegion S b := ⟨_,hardyChartPosition_mem S b θ,inv.2 θ⟩
  rw [Interacting.chart_periodized S (chartLift S b) inv.1 supp,indicator_of_mem mem]

/-- The inverse distance in the chart is square integrable on the unit cell. -/
theorem chart_inverse_distance (S : Lattice) (b : Fin 3 → ℝ) :
    MemLp (fun θ => ‖chartLift S b θ‖⁻¹) 2 μcell := by
  let c := fun i : Fin 3 => b i+1
  let K := fromCoord S '' Icc b c
  have hc : IsCompact K := isCompact_Icc.image (continuous_fromCoord S)
  have inside : hardyChartRegion S b ⊆ K := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,⟨fun i => (hv i).1.le,fun i => (hv i).2⟩,rfl⟩
  have pres := measurePreserving_hardyChartPosition S b
  have int := pres.integrable_comp_of_integrable ((locallyIntegrable_inv_norm_sq.integrableOn_isCompact hc).mono_set inside)
  apply (memLp_two_iff_integrable_sq pres.measurable.norm.inv.aestronglyMeasurable).mpr
  exact (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos S)) ENNReal.ofReal_ne_top).mp int

/-- A ball of fixed radius lies in the centred chart of every large supercell. -/
theorem eventual_collision_chart (L : Lattice) {R : ℝ} (hR : 0≤R) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ hl : 1≤l, closedBall (0:Phys) R ⊆
      hardyChartRegion (L.supercell l hl) (fun _ => -(1/2:ℝ)) := by
  obtain ⟨D,_,bd⟩ := CubePartition.primitive_chart_radius L hR
  obtain ⟨l₀,h₀⟩ := exists_nat_gt (16*D)
  refine ⟨l₀,fun l h hl y hy => ?_⟩
  rw [mem_closedBall,dist_zero_right] at hy
  have ht := CubePartition.fits_supercell L hl y D (bd y (fun j => (PiLp.norm_apply_le y j).trans hy))
    (h₀.trans_le (by exact_mod_cast h))
  refine ⟨toCoord _ y,fun j => ?_,fromCoord_toCoord _ _⟩
  obtain ⟨a,b⟩ := abs_lt.mp (ht j)
  exact ⟨by linarith,by linarith⟩

end ThermalCrystals.ForceBalance
