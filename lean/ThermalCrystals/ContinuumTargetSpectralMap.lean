import ThermalCrystals.ContinuumTargetSpectralSelection
import ThermalCrystals.ContinuumTargetSpectralKineticAverage
import ThermalCrystals.ContinuumTargetSpectralCompact
import ThermalCrystals.ContinuumTargetFloor

/-! Strong continuity and compact image on closed L² balls for the
actual continuum forward map used in the prescribed-target inverse. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell
abbrev ForwardFieldSpace := C(Cell,ℝ) × C(Cell,ℝ) × Lp ℝ 2 μcell

/-- Physical kinetic density of the very same continuum Bloch family used
by the two continuous diagonals in the forward map. -/
def forwardKineticDensity (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : V :=
  physicalZoneField L (fun k => kineticFibre (forwardBasis L hβ μ v k) β μ)

/-- Density, signed energy, and kinetic energy of one choice of the
same physical state, in their strong spatial topologies. -/
def forwardFields (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : ForwardFieldSpace :=
  (forwardDensity L hβ μ v, forwardSignedEnergy L hβ μ v, forwardKineticDensity L hβ μ v)

theorem forwardFields_tendsto_of_weak {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : V} {vs : ℕ → V} (hs : ∀ n, ‖vs n‖ ≤ W) (hv : ‖v‖ ≤ W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) :
    Tendsto (fun n => forwardFields L hβ μ (vs n)) atTop (𝓝 (forwardFields L hβ μ v)) := by
  let E n := forwardBasis L hβ μ (vs n)
  let F := forwardBasis L hβ μ v
  have h := joint_zone_fields (μ:=μ) hβ hW E F (fun n => enorm_le_of_norm_le (hs n)) (enorm_le_of_norm_le hv) weak
  exact h.1.prodMk_nhds (h.2.prodMk_nhds (joint_zone_kinetic hβ hW E F hs hv weak))

/-- The true continuum forward map is norm-to-norm continuous on the full
real L² input space. -/
theorem continuous_forwardFields (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Continuous (forwardFields L hβ μ) := by
  apply continuous_of_boundedWeakPassage
  intro W hW v vs hs hv hw
  exact forwardFields_tendsto_of_weak hβ hW hs hv hw

/-- The image of each closed L² ball is strongly compact in C×C×L².
Weak compactness supplies a genuine local potential still in the original
ball, and one common Bloch family supplies all three limit fields. -/
theorem isCompact_forwardFields_ball (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    IsCompact (forwardFields L hβ μ '' Metric.closedBall (0:V) W) := by
  apply compact_ball_image_of_boundedWeakPassage _ hW
  intro K hK v vs hs hv hw
  exact forwardFields_tendsto_of_weak hβ hK hs hv hw

end ThermalCrystals.ContinuumTarget
