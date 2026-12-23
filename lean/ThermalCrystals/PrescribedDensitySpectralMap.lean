module

public import ThermalCrystals.PrescribedDensitySpectralSelection
public import ThermalCrystals.PrescribedDensitySpectralKineticAverage
public import ThermalCrystals.PrescribedDensitySpectralCompact
public import ThermalCrystals.PrescribedDensityLowerBound

/-! The map that sends a potential in `L²` to its density, energy density and kinetic energy
density. It is continuous, and the image of every closed ball is compact. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
local notation "V" => Lp ℝ 2 μcell
/-- Triples of a continuous density, a continuous energy density and a kinetic energy density in
`L²`. -/
abbrev ForwardFieldSpace := C(Cell,ℝ) × C(Cell,ℝ) × Lp ℝ 2 μcell

/-- The kinetic energy density of the potential `v`, per unit volume. -/
def forwardKineticDensity (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : V :=
  cartesianZoneField L (fun k => kineticFibre (forwardBasis L hβ μ v k) β μ)

/-- The density, the energy density and the kinetic energy density of the potential `v`. -/
def forwardFields (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : ForwardFieldSpace :=
  (forwardDensity L hβ μ v, forwardSignedEnergy L hβ μ v, forwardKineticDensity L hβ μ v)

/-- If the potentials converge weakly in `L²` with bounded norms, the three densities converge in
norm. -/
theorem forwardFields_tendsto_of_weak {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : V} {vs : ℕ → V} (hs : ∀ n, ‖vs n‖ ≤ W) (hv : ‖v‖ ≤ W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) :
    Tendsto (fun n => forwardFields L hβ μ (vs n)) atTop (𝓝 (forwardFields L hβ μ v)) := by
  let E n := forwardBasis L hβ μ (vs n)
  let F := forwardBasis L hβ μ v
  have h := joint_zone_fields (μ:=μ) hβ hW E F (fun n => enorm_le_of_norm_le (hs n)) (enorm_le_of_norm_le hv) weak
  exact h.1.prodMk_nhds (h.2.prodMk_nhds (joint_zone_kinetic hβ hW E F hs hv weak))

/-- The map from the potential to the three densities is continuous in norm. -/
theorem continuous_forwardFields (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Continuous (forwardFields L hβ μ) := by
  apply continuous_of_boundedWeakPassage
  intro W hW v vs hs hv hw
  exact forwardFields_tendsto_of_weak hβ hW hs hv hw

/-- The image of a closed ball of `L²` is compact: a bounded sequence of potentials has a weakly
convergent subsequence, along which the densities converge in norm. -/
theorem isCompact_forwardFields_ball (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    IsCompact (forwardFields L hβ μ '' Metric.closedBall (0:V) W) := by
  apply compact_ball_image_of_boundedWeakPassage _ hW
  intro K hK v vs hs hv hw
  exact forwardFields_tendsto_of_weak hβ hK hs hv hw

end ThermalCrystals.PrescribedDensity
