module

public import ThermalCrystals.FermiDirac
public import ThermalCrystals.LatticeSums

/-!
# Density matrices on the primitive cell

A density matrix is given by a countable orthonormal family in L² of the cell and summable
occupations in [0,2]. Zero occupations are allowed and the family need not be complete: the
operator is zero on the orthogonal complement.

The kinetic energy and the density are first defined as sums of extended nonnegative numbers, so
that a divergent sum is not read as zero. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals

namespace DensityMatrix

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

/-- The operator `∑ n_i |φ_i⟩⟨φ_i|` of the density matrix. The sum converges absolutely by
`operator_summable`. -/
def operator (γ : DensityMatrix) : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell :=
  ∑' i, (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)

lemma operator_apply (γ : DensityMatrix) (f : Lp ℂ 2 μcell) :
    γ.operator f = ∑' i, (γ.n i : ℂ) • (inner ℂ (γ.vector i) f • γ.vector i) := by
  exact (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f).map_tsum γ.operator_summable

/-- The orbitals are eigenvectors of the operator, with the occupations as eigenvalues. -/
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

/-- The kinetic energy in the fibre at `κ`, as a sum of extended nonnegative numbers. The factor
one half is in `Lattice.kin`. -/
def kineticENN (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) : ℝ≥0∞ :=
  ∑' p : ℕ × (Fin 3 → ℤ), ENNReal.ofReal
    (γ.n p.1 * L.kin κ p.2 * ‖coeff (γ.φ p.1) p.2‖ ^ 2)

/-- The kinetic energy in the fibre at `κ` is finite. Orbitals with occupation zero do not
contribute. -/
def FiniteKinetic (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) : Prop :=
  γ.kineticENN L κ < ⊤

/-- The kinetic energy as a real number, when it is finite. -/
def kineticEnergy (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (_h : γ.FiniteKinetic L κ) : ℝ := (γ.kineticENN L κ).toReal

/-- The negative entropy `s(a)` of one level with occupation `a`, with both spins counted. It is
zero at `a = 0` and `a = 2`. -/
def occupationEntropy (a : ℝ) : ℝ := -fdEntropy a

/-- The negative entropy: the sum of `s(n_i)`, when it converges absolutely. -/
def entropy (γ : DensityMatrix) (_h : Summable (fun i => occupationEntropy (γ.n i))) : ℝ :=
  ∑' i, occupationEntropy (γ.n i)

/-- The free energy at inverse temperature `β` of a density matrix with finite kinetic energy and
entropy. -/
def freeEnergy (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) (β : ℝ)
    (hT : γ.FiniteKinetic L κ) (hS : Summable (fun i => occupationEntropy (γ.n i))) : ℝ :=
  γ.kineticEnergy L κ hT + β⁻¹ * γ.entropy hS

end DensityMatrix

end ThermalCrystals
