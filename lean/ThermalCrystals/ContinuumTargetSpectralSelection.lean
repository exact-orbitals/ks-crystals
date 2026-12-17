import ThermalCrystals.ContinuumTargetSpectralAverage
import ThermalCrystals.ContinuumTargetForward

/-! A single forward Bloch family at each potential, chosen through the
actual positive-temperature representation and carried into every spatial
field of the continuum inverse. -/

noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell

private def rawForwardDensity (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : Cell → ℝ :=
  (exists_forward (L:=L) hβ μ (Lp.memLp v)).choose

private def rawForwardRep (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) :
    BlochFDRep L β μ v (rawForwardDensity L hβ μ v) :=
  (exists_forward (L:=L) hβ μ (Lp.memLp v)).choose_spec.choose

/-- Each physical quasi-momentum sees the same chosen local potential. -/
def forwardBasis (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) (k : BZ) :=
  (rawForwardRep L hβ μ v).E k.val

/-- The physical density as an actual continuous map on the original cell. -/
def forwardDensity (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : C(Cell,ℝ) :=
  physicalZoneField L (fun k => densityFibre (forwardBasis L hβ μ v k) β μ)

/-- The signed physical energy density of the same orbitals. -/
def forwardSignedEnergy (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) : C(Cell,ℝ) :=
  physicalZoneField L (fun k => energyFibre (forwardBasis L hβ μ v k) β μ)

/-- The original FD orbitals represent the continuous spatial density
chosen by the direct forward map. All normalization and joint
integrability fields are inherited from the original representation. -/
def forwardBlochRep (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (v : V) :
    BlochFDRep L β μ v (forwardDensity L hβ μ v) where
  E := (rawForwardRep L hβ μ v).E
  summable := (rawForwardRep L hβ μ v).summable
  integrable := (rawForwardRep L hβ μ v).integrable
  density := by
    have h := density_average_ae hβ (Lp.memLp v) (rawForwardRep L hβ μ v)
    filter_upwards [h,(rawForwardRep L hβ μ v).density] with x he hd
    exact (congrArg (L.vol*·) he).trans hd

end ThermalCrystals.ContinuumTarget
