import ThermalCrystals.PeriodicGreenSymbol
import ThermalCrystals.SectorKinetic
import ThermalCrystals.CanonicalGibbsWeights
import ThermalCrystals.R1

/-! # The physical thermal crystal boundary

The data specifying a finite Gibbs state include its complete interacting eigensystem.
Only electron-dependent terms of the conducting Ewald energy occur in the spectral
equation. The omitted clamped nuclear and self energies are scalar shifts, which
cancel in the canonical probabilities. All measures below use physical volume.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice}

/-- All electrons are traced over spin, or exactly the specified number are up. -/
inductive SpinTrace (N : ℕ) where
  | full
  | fixed (up : Fin (N + 1))

def SpinTrace.space {N : ℕ} (s : SpinTrace N) (S : Lattice) :
    Submodule ℂ (SpaceSpinL2 S N) :=
  match s with
  | .full => FermionSpace S N
  | .fixed up => SpinSector S N up.val

/-- Configuration-dependent Coulomb energy in the mean-zero periodic Green convention.
The unordered electron pair sum counts each pair once. -/
def coulomb (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (x : Fin (M.q * l ^ 3) → Cell × Fin 2) : ℝ := by
  classical
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  exact (∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)) -
    (∑ i, ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G ((x i).1 - toCell (toCoord S (M.nuclearPosition l j a))))

/-- A full orthonormal spectral resolution of the physical canonical Hamiltonian.
The equation is in physical configuration space with the actual Fourier kinetic operator.
Completeness is in precisely the chosen fermionic sector. -/
structure GibbsCell (M : NeutralMotif Λ) (β : ℝ) (l : ℕ) (hl : 1 ≤ l) where
  trace : SpinTrace (M.q * l ^ 3)
  green : Cell → ℝ
  green_eq : IsPeriodicGreen (Λ.supercell l hl) green
  levels : CanonicalGibbsData ℕ
  temperature : levels.β = β
  ψ : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)
  ortho : Orthonormal ℂ ψ
  member : ∀ n, ψ n ∈ trace.space (Λ.supercell l hl)
  complete : ∀ f ∈ trace.space (Λ.supercell l hl), (∀ n, inner ℂ (ψ n) f = 0) → f = 0
  graph : ∀ n, sectorMemH2 (Λ.supercell l hl) (ψ n)
  eigen : ∀ n, ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
    sectorKinOp _ (ψ n) (graph n) x + (coulomb M l hl green x : ℂ) * ψ n x =
      (levels.energy n : ℂ) * ψ n x

/-- The joint probability law of all positions and spin labels in the canonical state. -/
def GibbsCell.configurationLaw {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) : Measure (Fin (M.q * l ^ 3) → Cell × Fin 2) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (canonicalGibbs B.levels n) •
    (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)).withDensity
      (fun x => ENNReal.ofReal (‖B.ψ n x‖ ^ 2))

/-- Fold the tags from reduced supercell coordinates to reduced primitive coordinates.
The same joint law enters both this marginal and the finite-volume count estimates. -/
def GibbsCell.primitiveMeasure {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) : Measure Cell :=
  ENNReal.ofReal ((l : ℝ) ^ 3)⁻¹ •
    ∑ i : Fin (M.q * l ^ 3), Measure.map (fun x => l • (x i).1) B.configurationLaw

/-- Any subsequence of increasing positive supercell sizes yielding the prescribed
primitive-cell measure in the topology of continuous tests. -/
def IsGibbsLimit (M : NeutralMotif Λ) (β : ℝ) (ν : Measure Cell) : Prop :=
  ∃ (l : ℕ → ℕ) (hl : ∀ j, 1 ≤ l j) (B : ∀ j, GibbsCell M β (l j) (hl j)),
    StrictMono l ∧ ∀ f : C(Cell, ℝ), Tendsto (fun j => ∫ θ, f θ ∂(B j).primitiveMeasure)
      atTop (𝓝 (∫ θ, f θ ∂ν))

/-- Weak cubic integrability, expressed through the physical volume of level sets. -/
def WeakCellL3 (Λ : Lattice) (v : Cell → ℝ) : Prop :=
  AEStronglyMeasurable v (cellMeasure Λ) ∧
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      t ^ 3 * (cellMeasure Λ).real {x | t < |v x|} ≤ C

/-- The target at every fixed positive temperature and for every fixed neutral motif.
The chosen limit measure and its same density appear in both inverse assertions. -/
def CrystalBoundary : Prop :=
  ∀ (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ), 0 < β →
    ∀ (ν : Measure Cell) [IsFiniteMeasure ν], IsGibbsLimit M β ν →
      ∃ d : C(Cell, ℝ), (∃ m > (0 : ℝ), ∀ x, m ≤ d x) ∧
        ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x)) ∧
        (∫ θ, d θ ∂cellMeasure Λ) = M.q ∧
        (∃ v, WeakCellL3 Λ v ∧ Nonempty (BlochFDRep Λ β 0 v d)) ∧
        ∀ (w : Cell → ℝ) (μ : ℝ), MemLp w 3 μcell → ¬ Nonempty (BlochFDRep Λ β μ w d)

/-- The physical limit output needed by either inverse route. The signed subtraction
uses the same Laplacian and same density that enter the inverse residual. -/
structure WardLimit (Λ : Lattice) (ν : Measure Cell) (q : ℕ)
    (V : Cell → ℝ) where
  d : C(Cell, ℝ)
  represents : ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x))
  floor : ∃ m > (0 : ℝ), ∀ x, m ≤ d x
  mass : (∫ θ, d θ ∂cellMeasure Λ) = q
  g : Cell → ℝ
  laplacian : IsLaplacian Λ d g
  laplacianL2 : MemLp g 2 μcell
  signedWard : MemLp (fun x => g x + 4 * V x * d x) 3 μcell

end ThermalCrystals.PhysicalBoundary
