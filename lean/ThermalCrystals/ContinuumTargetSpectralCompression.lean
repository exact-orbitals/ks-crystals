import ThermalCrystals.ContinuumTargetSpectralEnergy

/-! Finite Fourier tests for the FD density, signed energy, and covariant
kinetic density. They operate directly on the complete fibre operator. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ThermalCrystals.ContinuumTarget
open Uniqueness Passage
local notation "H" => Lp ℂ 2 μcell
local notation "Op" => H →L[ℂ] H
local notation "Mode" => Fin 3 → ℤ

/-- Evaluation after a finite Fourier multiplier. Constant multiplier one
tests the density. A physical covariant multiplier tests one derivative. -/
def fourierTest (Q : Finset Mode) (w : Mode → ℂ) (x : Cell) : H :=
  ∑ m ∈ Q, conj (w m*UnitAddTorus.mFourier m x) • (UnitAddTorus.mFourierBasis m : H)

private theorem continuous_fourierTest (Q : Finset Mode) :
    Continuous (fun p : (Mode → ℂ) × Cell => fourierTest Q p.1 p.2) := by
  unfold fourierTest
  apply continuous_finsetSum
  intro m _
  exact (Complex.continuous_conj.comp (((continuous_apply m).comp continuous_fst).mul
    ((UnitAddTorus.mFourier m).continuous.comp continuous_snd))).smul continuous_const

/-- Compressed spatial diagonal as a continuous real cell field. -/
def compressedDiagonal (Q : Finset Mode) (w : Mode → ℂ) (A : Op) : C(Cell,ℝ) where
  toFun x := (inner ℂ (fourierTest Q w x) (A (fourierTest Q w x))).re
  continuous_toFun := by
    have h := (continuous_fourierTest Q).comp ((continuous_const (y:=w)).prodMk continuous_id)
    exact Complex.continuous_re.comp (h.inner (A.continuous.comp h))

/-- Operator norm controls the full finite spatial observable in the
uniform topology, also for varying covariant multipliers. -/
theorem continuous_compressedDiagonal (Q : Finset Mode) :
    Continuous (fun p : (Mode → ℂ) × Op => compressedDiagonal Q p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h₁ : Continuous (fun p : ((Mode → ℂ) × Op) × Cell => p.1.1) := continuous_fst.comp continuous_fst
  have hx := (continuous_fourierTest Q).comp (h₁.prodMk continuous_snd)
  change Continuous (fun p : ((Mode → ℂ) × Op) × Cell =>
    (inner ℂ (fourierTest Q p.1.1 p.2) (p.1.2 (fourierTest Q p.1.1 p.2))).re)
  exact Complex.continuous_re.comp (hx.inner ((continuous_snd.comp continuous_fst).clm_apply hx))

/-- Hilbert-space evaluation of the finite Fourier sum of the original
cell representative. -/
theorem inner_fourierTest (Q : Finset Mode) (w : Mode → ℂ) (x : Cell) {f : Cell → ℂ}
    (hf : MemLp f 2 μcell) :
    inner ℂ (fourierTest Q w x) (cellToLp hf) =
      ∑ m ∈ Q, w m*UnitAddTorus.mFourier m x*coeff f m := by
  refine (sum_inner (𝕜:=ℂ) Q (fun m => conj (w m*UnitAddTorus.mFourier m x) • (UnitAddTorus.mFourierBasis m : H)) (cellToLp hf)).trans ?_
  apply Finset.sum_congr rfl
  intro m _
  erw [inner_smul_left,starRingEnd_self_apply]
  congr 1
  exact (coeff_eq_repr hf m).trans (HilbertBasis.repr_apply_apply ..) |>.symm

private theorem diagonal_pair_hasSum {b : HilbertBasis ℕ ℂ H} {A : Op} {a : ℕ → ℝ}
    (diag : ∀ i, A (b i) = (a i:ℂ) • b i) (y : H) :
    HasSum (fun i => a i*‖inner ℂ y (b i)‖^2) (inner ℂ y (A y)).re := by
  have h := Complex.hasSum_re (((b.hasSum_repr y).mapL A).mapL (innerSL ℂ y))
  change HasSum _ (inner ℂ y (A y)).re at h
  apply h.congr_fun
  intro i
  simp only [map_smul,diag,innerSL_apply_apply,HilbertBasis.repr_apply_apply]
  simp only [smul_eq_mul]
  rw [← inner_conj_symm y (b i),RCLike.norm_conj,mul_left_comm,mul_comm _ (conj _),Complex.conj_mul',←Complex.ofReal_pow,
    ←Complex.ofReal_mul,Complex.ofReal_re]

/-- The compressed diagonal equals the weighted orbital series in the
supplied eigenbasis, including every degeneracy. -/
theorem compressed_diagonal_hasSum {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (Q : Finset Mode) (w : Mode → ℂ) {a : ℕ → ℝ} (A : Op)
    (diag : ∀ i, A (hilbertBasis E i) = (a i:ℂ) • hilbertBasis E i) (x : Cell) :
    HasSum (fun i => a i * ‖∑ m ∈ Q, w m*UnitAddTorus.mFourier m x*coeff (E.φ i) m‖^2)
      (compressedDiagonal Q w A x) := by
  apply (diagonal_pair_hasSum diag (fourierTest Q w x)).congr_fun
  intro i
  rw [hilbertBasis_apply,show eigenvector E i = cellToLp (E.memL2 i) from rfl, inner_fourierTest]

/-- The density square uses precisely the spin-summed FD occupations of
the given continuum fibre. -/
theorem compressed_fd_hasSum {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (Q : Finset Mode) (w : Mode → ℂ) (β μ : ℝ)
    (hs : Summable fun i => fd β μ (E.ε i)) (x : Cell) :
    HasSum (fun i => fd β μ (E.ε i) * ‖∑ m ∈ Q, w m*UnitAddTorus.mFourier m x*coeff (E.φ i) m‖^2)
      (compressedDiagonal Q w (fdMatrix β μ E hs).operator x) := by
  apply compressed_diagonal_hasSum
  intro i
  rw [hilbertBasis_apply]
  exact DensityMatrix.operator_vector _ _

end ThermalCrystals.ContinuumTarget
