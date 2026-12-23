module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonalization of a finite positive combination of projections

Let `E` be a finite-dimensional complex inner product space. The quadratic form
`f ↦ ∑ₐ cₐ |⟨vₐ, f⟩|²` of finitely many vectors is diagonal in some orthonormal basis of `E`. -/

@[expose] public noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals

variable {E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The quadratic form `∑ₐ cₐ |⟨vₐ, f⟩|²` equals `∑ᵢ wᵢ |⟨uᵢ, f⟩|²` for an orthonormal basis `u` and
real numbers `w`. -/
theorem exists_orthonormalBasis_diagonal [Fintype ι] (b : OrthonormalBasis ι ℂ E) (A : Finset α)
    (c : α → ℝ) (v : α → E) :
    ∃ (u : OrthonormalBasis ι ℂ E) (w : ι → ℝ), ∀ f : E,
      ∑ i, w i * ‖⟪u i, f⟫_ℂ‖ ^ 2 = ∑ a ∈ A, c a * ‖⟪v a, f⟫_ℂ‖ ^ 2 := by
  have : FiniteDimensional ℂ E := b.toBasis.finiteDimensional_of_finite
  let T : E →ₗ[ℂ] E := ∑ a ∈ A, (c a : ℂ) • (innerₛₗ ℂ (v a)).smulRight (v a)
  have hT (f : E) : T f = ∑ a ∈ A, (c a : ℂ) • ⟪v a, f⟫_ℂ • v a := by
    simp [T, LinearMap.sum_apply]
  have symm : T.IsSymmetric := fun f g => by
    simp only [hT, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_conj_symm]
    exact Finset.sum_congr rfl fun a _ => by ring
  have form (f : E) : ⟪f, T f⟫_ℂ = ((∑ a ∈ A, c a * ‖⟪v a, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hT, inner_sum, inner_smul_right, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.mul_conj', inner_conj_symm]
  have card : Module.finrank ℂ E = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨(symm.eigenvectorBasis card).reindex e, symm.eigenvalues card ∘ e.symm, fun f => ?_⟩
  apply Complex.ofReal_injective
  rw [← form, ← (symm.eigenvectorBasis card).sum_inner_mul_inner f (T f), ← e.sum_comp]
  simp only [OrthonormalBasis.reindex_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← symm, symm.apply_eigenvectorBasis, inner_smul_left, ← Complex.conj_mul', inner_conj_symm]
  simp only [Complex.coe_algebraMap, Complex.conj_ofReal]
  ring

end ThermalCrystals
