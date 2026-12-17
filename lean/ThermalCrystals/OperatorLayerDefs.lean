import ThermalCrystals.FermiDirac
import ThermalCrystals.LatticeSums

/-!
# One-fibre density matrices: definitions

A matrix is represented by a countable
orthonormal family in the cell L² space and summable occupations in [0,2]. Zero occupations
are allowed, and completeness is not required: the operator is zero on the omitted kernel.
The rank-one operator series converges absolutely in operator norm. This is a nuclear
representation, independent of the subsequent trace-ideal input interface.

Kinetic energy and density are first defined as nonnegative extended sums, so no divergent
series receives the real tsum value zero. A finite kinetic state carries its finiteness
proof. The real entropy definition carries absolute summability explicitly.
-/
open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals

/-- Spectral representation of a positive trace-class cell operator with Pauli cap two.
The sum of occupations is finite. Orthonormality is the existing raw-function `inner2`
convention, and all orbitals represent actual L² vectors. -/
structure DensityMatrix where
  φ : ℕ → Cell → ℂ
  n : ℕ → ℝ
  memL2 : ∀ i, MemLp (φ i) 2 μcell
  orthonormal : ∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0
  occ_nonneg : ∀ i, 0 ≤ n i
  occ_le_two : ∀ i, n i ≤ 2
  trace_summable : Summable n

namespace DensityMatrix

/-- The represented L² vector, with no chosen pointwise normalization. -/
def vector (γ : DensityMatrix) (i : ℕ) : Lp ℂ 2 μcell := (γ.memL2 i).toLp (γ.φ i)

lemma vector_inner (γ : DensityMatrix) (i j : ℕ) :
    inner ℂ (γ.vector i) (γ.vector j) = inner2 (γ.φ i) (γ.φ j) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(γ.memL2 i).coeFn_toLp, (γ.memL2 j).coeFn_toLp] with x hx hy
  change inner ℂ ((γ.memL2 i).toLp _ x) ((γ.memL2 j).toLp _ x) = _
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_comm]

lemma orthonormal_vector (γ : DensityMatrix) : Orthonormal ℂ γ.vector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [γ.vector_inner]
  exact γ.orthonormal i j

lemma vector_norm (γ : DensityMatrix) (i : ℕ) : ‖γ.vector i‖ = 1 :=
  γ.orthonormal_vector.norm_eq_one i

lemma operator_summable (γ : DensityMatrix) :
    Summable (fun i => (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) := by
  apply Summable.of_norm
  convert γ.trace_summable using 1
  funext i
  change ‖(γ.n i : ℂ) • (rankOne ℂ (γ.vector i) (γ.vector i) : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell)‖ = γ.n i
  rw [norm_smul, norm_rankOne, γ.vector_norm, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (γ.occ_nonneg i)]

/-- The positive trace-class operator represented by the spectral data. The series is
absolutely convergent by `operator_summable`. -/
def operator (γ : DensityMatrix) : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell :=
  ∑' i, (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)

lemma operator_apply (γ : DensityMatrix) (f : Lp ℂ 2 μcell) :
    γ.operator f = ∑' i, (γ.n i : ℂ) • (inner ℂ (γ.vector i) f • γ.vector i) := by
  exact (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f).map_tsum γ.operator_summable

/-- The represented orbitals have exactly the recorded occupations as eigenvalues. -/
theorem operator_vector (γ : DensityMatrix) (j : ℕ) :
    γ.operator (γ.vector j) = (γ.n j : ℂ) • γ.vector j := by
  rw [γ.operator_apply]
  have he : (fun i => (γ.n i : ℂ) • (inner ℂ (γ.vector i) (γ.vector j) • γ.vector i)) =
      fun i => if i = j then (γ.n j : ℂ) • γ.vector j else 0 := by
    funext i
    rw [γ.vector_inner, γ.orthonormal]
    split_ifs with h
    · subst i
      simp
    · simp
  rw [he, tsum_ite_eq]

/-- Trace, finite by the summable-occupation field. -/
def trace (γ : DensityMatrix) : ℝ := ∑' i, γ.n i

/-- Density as an extended nonnegative sum. Its finiteness almost everywhere follows from
finite trace; defining it in ℝ≥0∞ prevents a divergent pointwise series being read as zero. -/
def densityENN (γ : DensityMatrix) (x : Cell) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (γ.n i * ‖γ.φ i x‖ ^ 2)

/-- Real density representative. Only an almost-everywhere representative is intended. -/
def density (γ : DensityMatrix) (x : Cell) : ℝ := (γ.densityENN x).toReal

/-- Nonnegative Fourier kinetic trace in one fibre, including the factor one half in
`Lattice.kin`. The extended double sum is meaningful without any finiteness assumption. -/
def kineticENN (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) : ℝ≥0∞ :=
  ∑' p : ℕ × (Fin 3 → ℤ), ENNReal.ofReal
    (γ.n p.1 * L.kin κ p.2 * ‖coeff (γ.φ p.1) p.2‖ ^ 2)

/-- Finite fibre kinetic energy; equivalent to the usual nonnegative kinetic trace being
finite, without requiring regularity of orbitals carrying occupation zero. -/
def FiniteKinetic (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) : Prop :=
  γ.kineticENN L κ < ⊤

/-- Real kinetic energy, with finiteness carried in the argument. -/
def kineticEnergy (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (_h : γ.FiniteKinetic L κ) : ℝ := (γ.kineticENN L κ).toReal

/-- The negative entropy s(a), expressed using the existing binary
entropy. `s(0)=s(2)=0`; there is no extra spin factor. -/
def occupationEntropy (a : ℝ) : ℝ := -fdEntropy a

/-- Finite trace entropy, with absolute summability explicit. -/
def entropy (γ : DensityMatrix) (_h : Summable (fun i => occupationEntropy (γ.n i))) : ℝ :=
  ∑' i, occupationEntropy (γ.n i)

/-- Free energy of a finite-kinetic, finite-entropy state at inverse temperature β.
The two terms and the factor β⁻¹ are explicitly separated. -/
def freeEnergy (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) (β : ℝ)
    (hT : γ.FiniteKinetic L κ) (hS : Summable (fun i => occupationEntropy (γ.n i))) : ℝ :=
  γ.kineticEnergy L κ hT + β⁻¹ * γ.entropy hS

end DensityMatrix

/-- An admissible finite-kinetic density matrix in a fixed fibre. Entropy summability will
be a theorem of finite kinetic energy, not an additional admissibility field. -/
structure FibreState (L : Lattice) (κ : Fin 3 → ℝ) where
  matrix : DensityMatrix
  finite_kinetic : matrix.FiniteKinetic L κ

end ThermalCrystals
