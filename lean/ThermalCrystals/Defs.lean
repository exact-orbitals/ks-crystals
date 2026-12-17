import Mathlib

/-!
# Thermal crystals: definitions for the one-body Bloch inverse

This file fixes the objects that the Bloch Fermi–Dirac inverse theorem (R1)
talks about. It uses no operator
theory: a Bloch Hamiltonian is described by its quadratic form, written in Fourier coefficients,
and a Fermi–Dirac state by an orthonormal basis of weak eigenfunctions of that form.

**Coordinates.** A primitive cell `ℝ³/Λ` is identified with the standard torus `Cell =
UnitAddTorus (Fin 3)` through `x = A θ`, where the columns of the invertible matrix `A` are the
primitive vectors. Functions on the cell are functions of the reduced coordinate `θ`. The measure
`μcell` is the Haar probability measure on `Cell` (the measure Mathlib's multivariate Fourier
series uses). A physical cell integral is `|det A|` times a `μcell` integral.

**Bloch fibres.** A reduced quasi-momentum `κ ∈ [0,1)³` gives the physical wave vector
`k = 2π A⁻ᵀ κ`. The Fourier mode `e^{2πi n·θ}` of a periodic Bloch factor has physical
momentum `2π A⁻ᵀ (n + κ)`, so the fibre kinetic form `½ ‖(∇ + i k) u‖²` is diagonal in Fourier
coefficients with symbol `kin A κ n = ½ |2π A⁻ᵀ (n + κ)|²`.

**Junk values.** Lean's integral of a non-integrable function and sum of a non-summable family
are `0`. Every definition below that integrates or sums carries the integrability or
summability condition that makes the value meaningful.
-/

open MeasureTheory Filter Topology Complex
open scoped ContDiff ENNReal

noncomputable section

namespace ThermalCrystals

/-- Reduced coordinates on a primitive cell. -/
abbrev Cell := UnitAddTorus (Fin 3)

/-- The Haar probability measure on the cell, the measure of Mathlib's multivariate Fourier
series. -/
def μcell : Measure Cell := Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure μcell := by unfold μcell; infer_instance

/-- `Lp` spaces with exponent 3 and 4 are normed spaces. -/
instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Physical space ℝ³ with the Euclidean metric. -/
abbrev Phys := EuclideanSpace ℝ (Fin 3)

/-- A Bravais lattice, given by an invertible matrix whose columns are primitive vectors. -/
structure Lattice where
  A : Matrix (Fin 3) (Fin 3) ℝ
  det_ne_zero : A.det ≠ 0

namespace Lattice

variable (L : Lattice)

/-- Volume of the primitive cell. -/
def vol : ℝ := |L.A.det|

/-- Physical momentum `2π A⁻ᵀ (n + κ)` of the Fourier mode `n` in the fibre `κ`. -/
def momentum (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) : Fin 3 → ℝ :=
  (2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec (fun i => (n i : ℝ) + κ i)

/-- Kinetic symbol `½ |2π A⁻ᵀ (n + κ)|²`. -/
def kin (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ℝ :=
  (1 / 2) * ∑ i, (L.momentum κ n i) ^ 2

/-- Symbol of the Laplacian on the cell: `−|2π A⁻ᵀ n|²`. -/
def lapSymbol (n : Fin 3 → ℤ) : ℝ := -(2 * L.kin 0 n)

/-- The periodic lift of a cell function to physical space: `V(x) = f(A⁻¹ x mod ℤ³)`. -/
def lift {β : Type*} (f : Cell → β) (x : Phys) : β :=
  f fun i => ((L.A⁻¹.mulVec (fun j => x j)) i : UnitAddCircle)

end Lattice

/-! ## Fourier coefficients and Sobolev conditions -/

/-- Fourier coefficient `∫ e^{−2πi n·θ} f(θ) dθ` of a cell function. -/
def coeff (f : Cell → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ∫ θ, UnitAddTorus.mFourier (-n) θ * f θ ∂μcell

/-- `f ∈ H¹` of the cell: square integrable with `Σ (1 + |n|²) |f̂(n)|² < ∞`. The condition does
not depend on the lattice or the fibre. -/
def MemH1 (f : Cell → ℂ) : Prop :=
  MemLp f 2 μcell ∧ Summable fun n : Fin 3 → ℤ => (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2

/-- Fibre kinetic form `½ ⟨(∇ + i k) f, (∇ + i k) g⟩`, meaningful when `f, g ∈ H¹`. -/
def kinForm (L : Lattice) (κ : Fin 3 → ℝ) (f g : Cell → ℂ) : ℂ :=
  ∑' n, (L.kin κ n : ℂ) * (starRingEnd ℂ (coeff f n) * coeff g n)

/-- `L²(μcell)` inner product `∫ conj f · g`. -/
def inner2 (f g : Cell → ℂ) : ℂ := ∫ θ, starRingEnd ℂ (f θ) * g θ ∂μcell

/-- `g` is the Laplacian of `ρ` in the sense of Fourier coefficients (equivalently, in the sense
of periodic distributions): both are integrable and `ĝ(n) = −|2π A⁻ᵀ n|² ρ̂(n)` for every `n`. -/
def IsLaplacian (L : Lattice) (ρ g : Cell → ℝ) : Prop :=
  Integrable ρ μcell ∧ Integrable g μcell ∧
    ∀ n, coeff (fun θ => (g θ : ℂ)) n = (L.lapSymbol n : ℂ) * coeff (fun θ => (ρ θ : ℂ)) n

/-- `ρ ∈ W^{2,p}` of the cell, stated as `ρ ∈ Lᵖ` with a Laplacian in `Lᵖ`. For `1 < p < ∞` this
is equivalent to the usual definition by the Calderón–Zygmund estimate. -/
def InW2p (L : Lattice) (p : ℝ≥0∞) (ρ : Cell → ℝ) : Prop :=
  MemLp ρ p μcell ∧ ∃ g, IsLaplacian L ρ g ∧ MemLp g p μcell

/-- A cell function is smooth when its periodic lift in reduced coordinates is `C^∞`.
The index is `∞` (smooth), not `ω` (analytic). -/
def IsSmoothCell {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : Cell → β) : Prop :=
  ContDiff ℝ ∞ fun y : Fin 3 → ℝ => f fun i => ((y i : ℝ) : UnitAddCircle)

/-! ## Potentials -/

/-- The Kato class `K₃` for a periodic potential: `v` is measurable, and the Newton-weighted mass
of its lift on small balls tends to zero uniformly in the centre. The smallness is stated with
lower integrals, so no integrability side condition is hidden. Measurability is part of the class:
without it, `∫ v · h` takes Lean's junk value `0` for a non-measurable `v`, the form would not see
`v`, and uniqueness statements would be false. -/
def Kato (L : Lattice) (v : Cell → ℝ) : Prop :=
  AEStronglyMeasurable v μcell ∧
  ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x : Phys,
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift v y| / dist x y) ≤ ENNReal.ofReal ε

/-- Fibre form `q_{v,κ}(f, g) = kinForm + ∫ v conj f g`. -/
def form (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (f g : Cell → ℂ) : ℂ :=
  kinForm L κ f g + ∫ θ, (v θ : ℂ) * (starRingEnd ℂ (f θ) * g θ) ∂μcell

/-- The form domain used for weak equations: `H¹` with `∫ |v| |f|² < ∞`. For a Kato potential
the second condition follows from the first. -/
def FormDom (v : Cell → ℝ) (f : Cell → ℂ) : Prop :=
  MemH1 f ∧ Integrable (fun θ => |v θ| * ‖f θ‖ ^ 2) μcell

/-- `(φ, ε)` is a weak eigenpair of the fibre form: `q(φ, ψ) = ε ⟨φ, ψ⟩` for every `ψ` in the
form domain. -/
def IsWeakEigen (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (φ : Cell → ℂ) (ε : ℝ) : Prop :=
  FormDom v φ ∧ ∀ ψ, FormDom v ψ → form L v κ φ ψ = (ε : ℂ) * inner2 φ ψ

/-- An orthonormal basis of `L²(μcell)` of weak eigenfunctions of the fibre form. For a Kato
potential the form is closed on `H¹`, and such a basis is exactly a complete eigenbasis of the
associated self-adjoint Bloch Hamiltonian (Kato includes measurability, so the potential
term of the form has no junk values on the form domain). -/
structure Eigenbasis (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) where
  φ : ℕ → Cell → ℂ
  ε : ℕ → ℝ
  memL2 : ∀ i, MemLp (φ i) 2 μcell
  orthonormal : ∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0
  complete : ∀ f : Cell → ℂ, MemLp f 2 μcell → (∀ i, inner2 (φ i) f = 0) → f =ᵐ[μcell] 0
  eigen : ∀ i, IsWeakEigen L v κ (φ i) (ε i)

/-! ## Fermi–Dirac densities -/

/-- Spin-summed Fermi–Dirac occupation `2 / (1 + e^{β(ε − μ)})` (Pauli cap 2). -/
def fd (β μ ε : ℝ) : ℝ := 2 / (1 + Real.exp (β * (ε - μ)))

/-- Reduced Brillouin zone `[0,1)³` (any unit cell of reduced quasi-momenta gives the same
fibres up to unitary equivalence). -/
def BZ : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ => Set.Ico 0 1

/-- Pointwise fibre density `Σ_i fd(ε_i) |φ_i(θ)|²`. -/
def fibreDensity {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (β μ : ℝ) (E : Eigenbasis L v κ)
    (θ : Cell) : ℝ :=
  ∑' i, fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2

/-- `ρ` is the Brillouin-zone-averaged Fermi–Dirac density of the periodic potential `v` at
inverse temperature `β` and chemical potential `μ`, with one potential and one `μ` in every
fibre. `ρ` is a physical density (per unit volume); the factor `vol` converts. -/
structure BlochFDRep (L : Lattice) (β μ : ℝ) (v ρ : Cell → ℝ) where
  E : ∀ κ : Fin 3 → ℝ, Eigenbasis L v κ
  summable : ∀ κ ∈ BZ, ∀ θ, Summable fun i => fd β μ ((E κ).ε i) * ‖(E κ).φ i θ‖ ^ 2
  integrable : Integrable (fun p : (Fin 3 → ℝ) × Cell => fibreDensity β μ (E p.1) p.2)
    ((volume.restrict BZ).prod μcell)
  density : ∀ᵐ θ ∂μcell, L.vol * ρ θ = ∫ κ in BZ, fibreDensity β μ (E κ) θ

/-- Γ-centred grid of `G³` reduced quasi-momenta `j / G`, `j ∈ {0, …, G−1}³`, each of weight
`G⁻³`. It contains `κ = 0`. -/
def gridPoint (G : ℕ) (j : Fin 3 → Fin G) : Fin 3 → ℝ := fun i => ((j i : ℕ) : ℝ) / G

/-- The finite-mesh version of `BlochFDRep`: the integral over the zone is replaced by the
equal-weight average over the Γ-centred grid of size `G³`. -/
structure GridFDRep (L : Lattice) (β μ : ℝ) (v ρ : Cell → ℝ) (G : ℕ) where
  E : ∀ κ : Fin 3 → ℝ, Eigenbasis L v κ
  summable : ∀ j θ, Summable fun i =>
    fd β μ ((E (gridPoint G j)).ε i) * ‖(E (gridPoint G j)).φ i θ‖ ^ 2
  density : ∀ᵐ θ ∂μcell,
    L.vol * ρ θ = ((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G, fibreDensity β μ (E (gridPoint G j)) θ

end ThermalCrystals
