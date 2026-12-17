import ThermalCrystals.SharedWardBareNuclearFold
import ThermalCrystals.TaggedCoulombMove
import ThermalCrystals.ElectronicKernelSampling

/-! The one-electron difference of the actual conducting-Ewald Hamiltonian
contains the primitive nuclear multiplier with electronic sign minus. The
physical configuration law permits every representative of both Green functions. -/
noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.PhysicalBoundary

/-- The unordered pairs containing a specified electron, retaining the
orientation of the actual finite-volume Hamiltonian for each pair. -/
def orientedTagPairs {N : ℕ} (G : Cell → ℝ) (x : SectorConfig N) (t : Fin N) (y : Cell) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Iio i,
    if i = t then G (y - (x j).1) else if j = t then G ((x i).1 - y) else 0

end ThermalCrystals.PhysicalBoundary
