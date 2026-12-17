import ThermalCrystals.GibbsShortRangeCutoffGradient
import ThermalCrystals.GibbsPairsHardy

/-! Exact change of variables for a tagged physical chart.  The spectator
coordinates retain their sector measure and the displayed spin is counted. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.SharedWard
open PhysicalBoundary

/-- Projection of the single translated physical fundamental chart, with physical
volume, is the original unnormalized spatial measure. -/
theorem project_chart_preserving (S : Lattice) (b : Fin 3 → ℝ) :
    MeasurePreserving (S.lift id) (volume.restrict (hardyChartRegion S b)) (cellMeasure S) := by
  let e := UnitAddTorus.measurableEquivPiIoc b
  have inv (θ : Cell) : S.lift id (hardyChartPosition S b θ) = θ := by
    have eqn : S.lift id (hardyChartPosition S b θ) = e.symm (e θ) := by
      change toCell (toCoord S (fromCoord S (e θ).val)) = toCell (e θ).val
      rw [toCoord_fromCoord]
    exact eqn.trans (e.symm_apply_apply θ)
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have m : Measurable (S.lift id) := ((continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp T.continuous).measurable
  have h := measurePreserving_hardyChartPosition S b
  refine ⟨m,?_⟩
  rw [← h.map_eq,Measure.map_map m h.measurable,show S.lift id ∘ hardyChartPosition S b = id from funext inv,Measure.map_id]

abbrev Frozen (n : ℕ) := Fin 2 × SectorConfig n

def frozenMeasure (S : Lattice) (n : ℕ) : Measure (Frozen n) := Measure.count.prod (fermionConfigMeasure S n)

def chartTag {n : ℕ} (S : Lattice) (i : Fin (n+1)) (z : Frozen n × Phys) : SectorConfig (n+1) :=
  frozenTag i z.1.2 (S.lift id z.2,z.1.1)

/-- Frozen coordinates on one fundamental cell are a disintegration of the
physical spin-position measure, in the order used by the two-tag Sobolev estimate. -/
theorem chartTag_preserving {n : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin (n+1)) :
    MeasurePreserving (chartTag S i) ((frozenMeasure S n).prod (volume.restrict (hardyChartRegion S b)))
      (fermionConfigMeasure S (n+1)) := by
  let μ := fermionConfigMeasure S n
  let ν := volume.restrict (hardyChartRegion S b)
  let c := (Measure.count : Measure (Fin 2))
  have sw : MeasurePreserving Prod.swap ((c.prod μ).prod ν) (ν.prod (c.prod μ)) := Measure.measurePreserving_swap
  have A := (measurePreserving_prodAssoc ν c μ).symm _
  have cell := ((project_chart_preserving S b).prod (MeasurePreserving.id c)).prod (MeasurePreserving.id μ)
  have ins := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) i).symm _
  exact ins.comp (cell.comp (A.comp sw))

end ThermalCrystals.SharedWard
