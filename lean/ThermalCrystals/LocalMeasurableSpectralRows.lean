import ThermalCrystals.LocalBlobWindowMeasurable
import ThermalCrystals.LocalMeasurableGramBasis

/-! # Measurable orthogonalization of the actual supercell window columns -/
noncomputable section
open MeasureTheory Set Finset Matrix
namespace ThermalCrystals.BlobBudget
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def windowGram (S : Lattice) (w : Fin n → X → Cell → ℝ) (t : X) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ θ, w i t θ * w j t θ ∂cellMeasure S

/-- Rotate one finite block of jointly measurable real supercell columns.
The columns and diagonal occupations share a measurable witness on every
old configuration, including those with repeated or zero eigenvalues. -/
theorem measurable_window_rotation (S : Lattice) (w : Fin n → X → Cell → ℝ)
    (hw : ∀ i, Measurable (Function.uncurry (w i))) :
    ∃ Q : X → Matrix (Fin n) (Fin n) ℝ, (∀ i j, Measurable (fun t => Q t i j)) ∧
      (∀ j, Measurable (fun v : X × Cell => ∑ i, Q v.1 i j * w i v.1 v.2)) ∧
      ∀ t, (Q t)ᵀ * Q t = 1 ∧ Q t * (Q t)ᵀ = 1 ∧
        ∀ i j, i ≠ j → ((Q t)ᵀ * windowGram S w t * Q t) i j = 0 := by
  let G := windowGram S w
  have sym (t) : (G t).IsHermitian := by
    ext i j
    change (star (∫ θ, w j t θ * w i t θ ∂cellMeasure S)) = _
    simp only [star_trivial]
    exact integral_congr_ae (ae_of_all _ fun θ => mul_comm _ _)
  let g := fun t => (⟨G t,sym t⟩ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsHermitian})
  have mg : Measurable g := (Measurable.of_eval_matrix G (measurable_window_gram S hw)).subtype_mk
  obtain ⟨Q,mQ,diag⟩ := measurable_gram_basis n
  refine ⟨Q ∘ g,fun i j => (mQ i j).comp mg,?_,fun t => diag (g t)⟩
  intro j
  exact Finset.measurable_sum _ fun i _ => (((mQ i j).comp mg).comp measurable_fst).mul (hw i)

/-- The integral of a rotated pair is exactly its Gram matrix entry. -/
theorem rotated_window_inner (S : Lattice) (w : Fin n → X → Cell → ℝ) (t : X)
    (hw : ∀ i, MemLp (w i t) 2 (cellMeasure S)) (Q : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    (∫ θ, (∑ i, Q i j * w i t θ) * (∑ l, Q l k * w l t θ) ∂cellMeasure S) =
      (Qᵀ * windowGram S w t * Q) j k := by
  have prod (i l) : Integrable (fun θ => w i t θ * w l t θ) (cellMeasure S) := (hw i).integrable_mul (hw l)
  let f := fun l i θ => (Q i j * Q l k) * (w i t θ * w l t θ)
  have hfi (l i) : Integrable (f l i) (cellMeasure S) := (prod i l).const_mul _
  have eqn θ : (∑ i, Q i j * w i t θ) * (∑ l, Q l k * w l t θ) = ∑ l, ∑ i, f l i θ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by dsimp [f]; ring
  simp_rw [eqn]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun i _ => hfi l i))]
  simp_rw [integral_finsetSum _ (fun i _ => hfi _ i)]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,windowGram,sum_mul,f,integral_const_mul]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

end ThermalCrystals.BlobBudget
