module

public import ThermalCrystals.LocalMeasurableSpectralRows
public import ThermalCrystals.LocalMeasurableOccupations

/-! Normalization of the rotated functions with positive occupation. These are the only orbitals
that occur in the trial state. -/

@[expose] public noncomputable section
open MeasureTheory Finset Matrix
namespace ThermalCrystals.CanonicalOccupations
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An orbital in a set of positive probability has positive mean occupation. -/
theorem PauliLaw.pos_of_mem {X : ι → ℝ} {q : ℕ} (P : PauliLaw X q)
    {I : Finset ι} (hI : 0 < P.prob I) {i : ι} (hi : i ∈ I) : 0 < X i := by
  have h := single_le_sum (f:=fun J => P.prob J * occupied J i)
    (fun J _ => mul_nonneg (P.nonneg J) (by simp [occupied]; split <;> norm_num)) (mem_univ I)
  rw [show ∑ J, P.prob J * occupied J i = X i from P.mean i] at h
  simpa [occupied,hi] using (lt_of_lt_of_le (by simpa [occupied,hi] using hI : 0<P.prob I*occupied I i) h)

end ThermalCrystals.CanonicalOccupations
namespace ThermalCrystals.Crowding
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The rotated function divided by the square root of its occupation, which is its squared norm.
-/
def normalizedWindowRow (w : Fin n → X → Cell → ℝ) (Q : X → Matrix (Fin n) (Fin n) ℝ)
    (occ : X → Fin n → ℝ) (j : Fin n) (t : X) (θ : Cell) : ℝ :=
  (Real.sqrt (occ t j))⁻¹ * ∑ i, Q t i j * w i t θ

theorem normalizedWindowRow_measurable (w : Fin n → X → Cell → ℝ)
    (Q : X → Matrix (Fin n) (Fin n) ℝ) (occ : X → Fin n → ℝ)
    (hocc : ∀ j, Measurable (fun t => occ t j))
    (mq : ∀ j, Measurable (fun v : X × Cell => ∑ i, Q v.1 i j*w i v.1 v.2))
    (j : Fin n) : Measurable (Function.uncurry (normalizedWindowRow w Q occ j)) :=
  ((Real.continuous_sqrt.measurable.comp ((hocc j).comp measurable_fst)).inv).mul (mq j)

omit [MeasurableSpace X] in
/-- The orbitals in a set of positive probability are orthonormal. -/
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
    rw [ite_eq_left rfl,diagonal_apply_eq]
    change (Real.sqrt (occ t j))⁻¹ * (Real.sqrt (occ t j))⁻¹ * occ t j = 1
    rw [← sq,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  · rw [ite_eq_right eq,diagonal_apply_ne _ (fun h => eq (Subtype.ext h)),mul_zero]

end ThermalCrystals.Crowding
