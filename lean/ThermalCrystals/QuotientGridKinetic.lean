import ThermalCrystals.QuotientDivision
import ThermalCrystals.GridOrbitalBounds
import ThermalCrystals.QuotientGridMoments
import ThermalCrystals.ResidualSummation

/-! Thermal kinetic density in the ground-state quotient variables. All derivatives
are the physical Fourier covariant derivatives at the actual grid momenta. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientThermal
open _root_.ThermalCrystals.Quotient
variable {L : Lattice} {v ρ g : Cell → ℝ} {G : ℕ} {β μ : ℝ}
local notation "J" => Fin 3 → Fin G

/-- Physical Bloch derivative of an orbital of this grid witness. -/
def orbitalGrad (R : GridFDRep L β μ v ρ G) (j : J) (n : ℕ) (a : Fin 3) :=
  covGrad L (gridPoint G j) ((R.E (gridPoint G j)).eigen n).1.1 a

def gridQuotient (R : GridFDRep L β μ v ρ G) (g : Cell → ℝ) (j : J) (n : ℕ) (x : Cell) :=
  (R.E (gridPoint G j)).φ n x / (g x : ℂ)

/-- A Cartesian component of the spin-summed thermal kinetic density, with the
physical 1/2 kinetic prefactor and normalized Haar-cell measure. -/
def kineticComponent (R : GridFDRep L β μ v ρ G) (a : Fin 3) (x : Cell) : ℝ :=
  (1/2 : ℝ) * moment R (fun j n => ‖orbitalGrad R j n a x‖^2)

/-- The pointwise occupation-weighted kinetic density in Haar normalization. -/
def kineticDensity (R : GridFDRep L β μ v ρ G) (x : Cell) := ∑ a, kineticComponent R a x

end ThermalCrystals.QuotientThermal
