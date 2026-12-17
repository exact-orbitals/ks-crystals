import Common.H1

/-! # Shared analysis lemmas: Defs

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian

noncomputable section

namespace CoulombSystems

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- Smooth compactly supported real test functions whose support lies in the open set `U`.
`testFns univ` is `C_c^∞(ℝ³)`. -/
def testFns (U : Set R3) : Set (R3 → ℝ) :=
  {ζ | ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U}

/-- `∫ f²`, the squared `L²` norm, for functions used as test functions. -/
def sqL2 (f : R3 → ℝ) : ℝ := ∫ x, f x ^ 2

/-- The form `q_v(ζ) = ½ ∫ |∇ζ|² + ∫ v ζ²` on test functions. For `ζ ∈ testFns U` and `v`
integrable on compact subsets of `U` both integrals are absolutely convergent.
The parentheses matter: the body of `∫ x,` extends over `+`, so without them the potential term
would sit inside the kinetic integral. -/
def qform (v : R3 → ℝ) (ζ : R3 → ℝ) : ℝ :=
  (1 / 2) * (∫ x, ‖gradient ζ x‖ ^ 2) + ∫ x, v x * ζ x ^ 2

/-- The global Kato class `K₃`: `v` is measurable and the Newton-weighted mass of `|v|` on
small balls tends to zero uniformly in the centre. Lower integrals, so no integrability side
condition is hidden. -/
def Kato (v : R3 → ℝ) : Prop :=
  AEStronglyMeasurable v vol3 ∧
  ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x : R3,
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal (|v y| / dist x y) ≤ ENNReal.ofReal ε

/-- A spin-summed one-body matrix `γ = Σ nᵢ |φᵢ⟩⟨φᵢ|` of `N` electrons with two spin states:
real orbitals, orthonormal in `L²` among the occupied ones, occupations in `[0, 2]` summing to
`N`. Entries with `nᵢ = 0` carry no constraint. Every real symmetric trace-class `γ` with
`0 ≤ γ ≤ 2` and `Tr γ = N` has this form (spectral theorem), so no trace-class theory is needed
in statements. -/
structure Ensemble (N : ℕ) where
  φ : ℕ → R3 → ℝ
  n : ℕ → ℝ
  memL2 : ∀ i, n i ≠ 0 → MemLp (φ i) 2 vol3
  orthonormal : ∀ i j, n i ≠ 0 → n j ≠ 0 → ∫ x, φ i x * φ j x = if i = j then 1 else 0
  occ_nonneg : ∀ i, 0 ≤ n i
  occ_le_two : ∀ i, n i ≤ 2
  trace : HasSum n (N : ℝ)

namespace Ensemble

variable {N : ℕ}

/-- `γ` has kinetic energy `T = ½ Σ nᵢ ∫ |∇φᵢ|²`: every occupied orbital is in `H¹` with the
given `L²` weak gradient, and the sum converges to `T`. -/
def HasKinetic (γ : Ensemble N) (T : ℝ) : Prop :=
  ∃ g : ℕ → R3 → R3, (∀ i, γ.n i ≠ 0 → IsH1Gradient (γ.φ i) (g i)) ∧
    HasSum (fun i => (1 / 2) * γ.n i * ∫ x, ‖g i x‖ ^ 2) T

/-- `γ` has finite kinetic energy. -/
def FiniteKinetic (γ : Ensemble N) : Prop := ∃ T, γ.HasKinetic T

end Ensemble

/-- `g` is the distributional Laplacian of the locally integrable `ρ`:
`∫ ρ Δφ = ∫ g φ` for every test function `φ`. -/
def IsDistLaplacian (ρ g : R3 → ℝ) : Prop :=
  LocallyIntegrable ρ vol3 ∧ LocallyIntegrable g vol3 ∧
    ∀ φ ∈ testFns univ, ∫ x, ρ x * Δ φ x = ∫ x, g x * φ x

/-- Configuration space `ℝ^{3N}` of `N` electrons, with coordinates `(j, a)`: electron `j`,
Cartesian component `a`. -/
abbrev Config (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)

/-- Spin configurations `σ : Fin N → Fin 2` (`0` up, `1` down). -/
abbrev Spins (N : ℕ) := Fin N → Fin 2

/-- Position of electron `j`. -/
def pos {N : ℕ} (x : Config N) (j : Fin N) : R3 := WithLp.toLp 2 fun a => x (j, a)

/-- The configuration with electron positions `p`. -/
def ofPos {N : ℕ} (p : Fin N → R3) : Config N := WithLp.toLp 2 fun q => p q.1 q.2

/-- Clamped nuclei: distinct positions `R a` and positive charges `Z a`. -/
structure Molecule where
  M : ℕ
  R : Fin M → R3
  Z : Fin M → ℝ
  R_injective : Function.Injective R
  Z_pos : ∀ a, 0 < Z a

/-- Total potential of `N` electrons: nuclear attraction plus electron repulsion,
`−Σ_{j,a} Z_a/|x_j − R_a| + Σ_{j<k} 1/|x_j − x_k|`. The nuclear repulsion is a constant and is
omitted. -/
def Vtot (mol : Molecule) {N : ℕ} (x : Config N) : ℝ :=
  -(∑ j, ∑ a, mol.Z a / dist (pos x j) (mol.R a)) +
    ∑ j : Fin N, ∑ k : Fin N, if j < k then 1 / dist (pos x j) (pos x k) else 0

/-- Weak gradient of a complex function on configuration space, by integration by parts against
real smooth compactly supported tests, in every direction `w`. The pairing `⟪g x, w⟫` is
`Σ_q g x q · w q`. This is a separate many-electron predicate; no result about it is claimed. -/
def HasWeakGradientN {N : ℕ} (f : Config N → ℂ) (g : Config N → Fin N × Fin 3 → ℂ) : Prop :=
  ∀ φ : Config N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Config N,
    ∫ x, f x * (fderiv ℝ φ x w : ℂ) = -∫ x, (∑ q, g x q * (w q : ℂ)) * (φ x : ℂ)

/-- An `N`-electron state in the form domain of the Coulomb Hamiltonian, with spin: components
`ψ σ ∈ L²(ℝ^{3N})` with `L²` weak gradients `g σ`, antisymmetric under exchange of electrons
(positions and spins together), and with `∫ |V_tot| |ψ σ|² < ∞`. The integrability is carried
here so that the energy below is an honest integral; for Coulomb potentials it follows from
`H¹` by Hardy's inequality. -/
structure State (mol : Molecule) (N : ℕ) where
  ψ : Spins N → Config N → ℂ
  g : Spins N → Config N → Fin N × Fin 3 → ℂ
  memL2 : ∀ σ, MemLp (ψ σ) 2 volume
  gradL2 : ∀ σ q, MemLp (fun x => g σ x q) 2 volume
  weak : ∀ σ, HasWeakGradientN (ψ σ) (g σ)
  antisymm : ∀ (π : Equiv.Perm (Fin N)) (σ : Spins N), ∀ᵐ x ∂(volume : Measure (Config N)),
    ψ (σ ∘ π) (ofPos fun j => pos x (π j)) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ σ x
  potential : ∀ σ, Integrable (fun x => |Vtot mol x| * ‖ψ σ x‖ ^ 2) volume

namespace State

variable {mol : Molecule} {N : ℕ}

/-- `L²` inner product `Σ_σ ∫ conj(ψ σ) φ σ` on the space with spin. -/
def inner (s t : State mol N) : ℂ :=
  ∑ σ, ∫ x, starRingEnd ℂ (s.ψ σ x) * t.ψ σ x

/-- `s` is normalized. -/
def Normalized (s : State mol N) : Prop := inner s s = 1

/-- The Coulomb form `⟨s, H t⟩ = Σ_σ ∫ ½ Σ_q conj(∇s) ∇t + V_tot conj(s) t`. -/
def form (s t : State mol N) : ℂ :=
  ∑ σ, ∫ x, ((1 / 2 : ℂ) * ∑ q, starRingEnd ℂ (s.g σ x q) * t.g σ x q +
    (Vtot mol x : ℂ) * (starRingEnd ℂ (s.ψ σ x) * t.ψ σ x))

/-- The energy `⟨s, H s⟩`, a real number. -/
def energy (s : State mol N) : ℝ := (form s s).re

end State

/-- The unit vector `e_z`. -/
def ez : R3 := EuclideanSpace.single 2 1

end CoulombSystems
