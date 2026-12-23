module

public import ThermalCrystals.Ground.Occupation

/-!
# The Fourier matrix of a density matrix

The Fourier matrix `⟨e_a, γ e_b⟩` of a density matrix on the cell. Its quadratic form on finitely
many modes is real, nonnegative and at most twice the squared norm of the coefficients.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

local notation "H" => Lp ℂ 2 μcell
local notation "Z" => Fin 3 → ℤ

/-- The Fourier Hilbert basis of the cell. -/
def fourierBasis : HilbertBasis Z ℂ H := UnitAddTorus.mFourierBasis (d := Fin 3)

/-- The Fourier modes of the cell. -/
def fourierVector (a : Z) : H := fourierBasis a

theorem fourierVector_inner (a b : Z) :
    inner ℂ (fourierVector a) (fourierVector b) = if a = b then 1 else 0 := by
  have h := fourierBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  exact h a b

/-- Parseval in the Fourier basis of the cell. -/
theorem hasSum_fourier_norm_sq (z : H) :
    HasSum (fun a => ‖inner ℂ (fourierVector a) z‖ ^ 2) (‖z‖ ^ 2) := by
  have h := fourierBasis.hasSum_inner_mul_inner z z
  have h' := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply] at h'
  convert h' using 1
  · funext a
    change ‖inner ℂ (fourierVector a) z‖ ^ 2 =
      (inner ℂ z (fourierVector a) * inner ℂ (fourierVector a) z).re
    rw [← inner_conj_symm z (fourierVector a), Complex.conj_mul']
    norm_cast
  · rw [inner_self_eq_norm_sq_to_K]
    norm_cast

/-- The Fourier matrix `⟨e_a, γ e_b⟩` of the spin-summed occupation. -/
def fourierEntry (γ : DensityMatrix) (a b : Z) : ℂ :=
  inner ℂ (fourierVector a) (γ.operator (fourierVector b))

/-- The quadratic form of the Fourier matrix is the form of the operator on finite combinations
of modes. -/
theorem fourierEntry_quadratic (γ : DensityMatrix) (S : Finset Z) (c : Z → ℂ) :
    ∑ a ∈ S, ∑ b ∈ S, conj (c a) * c b * fourierEntry γ a b =
      inner ℂ (∑ a ∈ S, c a • fourierVector a) (γ.operator (∑ b ∈ S, c b • fourierVector b)) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, inner_smul_right, fourierEntry]
  ring

theorem norm_sq_fourier_combination (S : Finset Z) (c : Z → ℂ) :
    ‖∑ a ∈ S, c a • fourierVector a‖ ^ 2 = ∑ a ∈ S, ‖c a‖ ^ 2 := by
  have hi := fourierBasis.orthonormal.inner_sum c c S
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), show ∑ a ∈ S, c a • fourierVector a =
    ∑ a ∈ S, c a • fourierBasis a from rfl, hi]
  rw [RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.conj_mul']
  norm_cast

theorem fourierEntry_diag (γ : DensityMatrix) (a : Z) :
    (fourierEntry γ a a).re = γ.modeOccupation a := by
  unfold DensityMatrix.modeOccupation
  exact congrArg Complex.re (γ.traceFunctional_rankOne (fourierVector a) (fourierVector a)).symm

/-- The quadratic form of a Fourier matrix on a finite set of modes. -/
def fourierQuadratic (M : Z → Z → ℂ) (S : Finset Z) (c : Z → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ S, conj (c a) * c b * M a b

/-- Hermitian, positive semidefinite, and bounded by two on the modes in `S`. -/
def OccupationBoundOn (M : Z → Z → ℂ) (S : Finset Z) (c : Z → ℂ) : Prop :=
  (fourierQuadratic M S c).im = 0 ∧ 0 ≤ (fourierQuadratic M S c).re ∧
    (fourierQuadratic M S c).re ≤ 2 * ∑ a ∈ S, ‖c a‖ ^ 2

theorem occupationBoundOn_fourierEntry (γ : DensityMatrix) (S : Finset Z) (c : Z → ℂ) :
    OccupationBoundOn (fourierEntry γ) S c := by
  have h := fourierEntry_quadratic γ S c
  unfold OccupationBoundOn fourierQuadratic
  rw [h, ← norm_sq_fourier_combination S c]
  exact ⟨γ.operator_quadratic_im_zero _, γ.operator_pauli _⟩

end ThermalCrystals.Ground
