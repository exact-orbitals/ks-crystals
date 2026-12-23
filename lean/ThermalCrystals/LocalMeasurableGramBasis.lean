module

public import ThermalCrystals.MeasurableCompactSelection
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! An orthogonal matrix that diagonalizes a real symmetric matrix can be chosen as a measurable
function of the matrix. -/

@[expose] public noncomputable section
open Set MeasureTheory Matrix
namespace ThermalCrystals.Crowding

/-- There is a measurable function `Q` on the real symmetric matrices with `Q(G)` orthogonal and
`Q(G)ᵀ G Q(G)` diagonal. -/
theorem measurable_gram_basis (n : ℕ) :
    let X := {G : Matrix (Fin n) (Fin n) ℝ // G.IsHermitian}
    ∃ Q : X → Matrix (Fin n) (Fin n) ℝ, (∀ i j, Measurable (fun t => Q t i j)) ∧
      ∀ t, (Q t)ᵀ * Q t = 1 ∧ Q t * (Q t)ᵀ = 1 ∧
        ∀ i j, i ≠ j → ((Q t)ᵀ * t.val * Q t) i j = 0 := by
  classical
  intro X
  let Y := Fin n → Fin n → Icc (-1:ℝ) 1
  let : Nonempty (Icc (-1:ℝ) 1) := ⟨⟨0,by norm_num,by norm_num⟩⟩
  let B (s : Y) : Matrix (Fin n) (Fin n) ℝ := fun i j => s i j
  have hB : Continuous B := continuous_matrix fun i j =>
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  let Q := fun t : X × Y => B t.2
  have hQ : Continuous Q := hB.comp continuous_snd
  have hG : Continuous (fun t : X × Y => t.1.val) := continuous_subtype_val.comp continuous_fst
  let R : Set (X × Y) := {t | (Q t)ᵀ * Q t = 1 ∧ Q t * (Q t)ᵀ = 1 ∧
    ∀ i j, i ≠ j → ((Q t)ᵀ * t.1.val * Q t) i j = 0}
  have closed : IsClosed R := by
    simp only [R,Set.ofPred_and,Set.ofPred_forall]
    apply (isClosed_eq (hQ.matrix_transpose.matrix_mul hQ) continuous_const).inter
    apply (isClosed_eq (hQ.matrix_mul hQ.matrix_transpose) continuous_const).inter
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (((hQ.matrix_transpose.matrix_mul hG).matrix_mul hQ).matrix_elem i j) continuous_const
  have hne (t : X) : ∃ s : Y, (t,s) ∈ R := by
    let U := t.property.eigenvectorUnitary
    let M : Matrix (Fin n) (Fin n) ℝ := U
    have left : Mᵀ*M = 1 := by simpa [M, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    have right : M*Mᵀ = 1 := by simpa [M, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have bound (i j : Fin n) : M i j ∈ Icc (-1:ℝ) 1 := by
      have eqn := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j j) left
      simp [Matrix.mul_apply,← sq] at eqn
      have le := Finset.single_le_sum (f := fun k => (M k j)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      constructor <;> nlinarith
    refine ⟨fun i j => ⟨M i j,bound i j⟩,left,right,?_⟩
    intro i j ne
    have diag := t.property.conjStarAlgAut_star_eigenvectorUnitary
    have atij := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) diag
    change (Mᵀ * t.val * M) i j = 0
    simpa [M,U,Unitary.conjStarAlgAut_star_apply,Matrix.diagonal_apply_ne _ ne,
      Matrix.star_eq_conjTranspose] using atij
  obtain ⟨f,mf,spec⟩ := measurable_compact_selection R closed hne
  exact ⟨fun t => B (f t),fun i j => ((hB.matrix_elem i j).measurable.comp mf),spec⟩

end ThermalCrystals.Crowding
