import ThermalCrystals.LocalMeasurableSpectralRows
import ThermalCrystals.LocalMeasurableOccupations

/-! # Normalization only on occupied physical Gram columns -/
noncomputable section
open MeasureTheory Finset Matrix
namespace ThermalCrystals.CanonicalOccupations
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every occupied index of a positive-probability mask has positive
occupation. No completion of a zero-eigenspace by extra orbitals is needed. -/
theorem PauliLaw.pos_of_mem {X : ι → ℝ} {q : ℕ} (P : PauliLaw X q)
    {I : Finset ι} (hI : 0 < P.prob I) {i : ι} (hi : i ∈ I) : 0 < X i := by
  have h := single_le_sum (f:=fun J => P.prob J * occupied J i)
    (fun J _ => mul_nonneg (P.nonneg J) (by simp [occupied]; split <;> norm_num)) (mem_univ I)
  rw [show ∑ J, P.prob J * occupied J i = X i from P.mean i] at h
  simpa [occupied,hi] using (lt_of_lt_of_le (by simpa [occupied,hi] using hI : 0<P.prob I*occupied I i) h)

end ThermalCrystals.CanonicalOccupations
namespace ThermalCrystals.BlobBudget
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def normalizedWindowRow (w : Fin n → X → Cell → ℝ) (Q : X → Matrix (Fin n) (Fin n) ℝ)
    (occ : X → Fin n → ℝ) (j : Fin n) (t : X) (θ : Cell) : ℝ :=
  (Real.sqrt (occ t j))⁻¹ * ∑ i, Q t i j * w i t θ

theorem normalizedWindowRow_measurable (w : Fin n → X → Cell → ℝ)
    (Q : X → Matrix (Fin n) (Fin n) ℝ) (occ : X → Fin n → ℝ)
    (hocc : ∀ j, Measurable (fun t => occ t j))
    (mq : ∀ j, Measurable (fun v : X × Cell => ∑ i, Q v.1 i j*w i v.1 v.2))
    (j : Fin n) : Measurable (Function.uncurry (normalizedWindowRow w Q occ j)) :=
  ((Real.continuous_sqrt.measurable.comp ((hocc j).comp measurable_fst)).inv).mul (mq j)

/-- On each mask with positive canonical probability, the selected
physical rows are orthonormal, including in the presence of zero Gram modes. -/
theorem normalizedWindowRow_occupied_inner (S : Lattice) (w : Fin n → X → Cell → ℝ)
    (t : X) (hw : ∀ i, MemLp (w i t) 2 (cellMeasure S)) (Q : X → Matrix (Fin n) (Fin n) ℝ)
    (occ : X → Fin n → ℝ) (diag : (Q t)ᵀ * windowGram S w t * Q t = diagonal (occ t))
    {q : ℕ} (P : CanonicalOccupations.PauliLaw (occ t) q) {I : Finset (Fin n)}
    (hI : 0 < P.prob I) (j k : I) :
    (∫ θ, normalizedWindowRow w Q occ j t θ * normalizedWindowRow w Q occ k t θ ∂cellMeasure S) =
      if j = k then 1 else 0 := by
  let z (j : Fin n) (θ : Cell) := ∑ i, Q t i j * w i t θ
  let b (j : Fin n) := (Real.sqrt (occ t j))⁻¹
  have eqn θ : normalizedWindowRow w Q occ j t θ * normalizedWindowRow w Q occ k t θ =
      (b j * b k) * (z j θ * z k θ) := by unfold normalizedWindowRow b z; ring
  simp_rw [eqn,integral_const_mul]
  rw [show (∫ θ, z j θ * z k θ ∂cellMeasure S) = _ from rotated_window_inner S w t hw (Q t) j k,diag]
  by_cases eq : j=k
  · subst k
    have pos := P.pos_of_mem hI j.property
    rw [if_pos rfl,diagonal_apply_eq]
    change (Real.sqrt (occ t j))⁻¹ * (Real.sqrt (occ t j))⁻¹ * occ t j = 1
    rw [← sq,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  · rw [if_neg eq,diagonal_apply_ne _ (fun h => eq (Subtype.ext h)),mul_zero]

end ThermalCrystals.BlobBudget
