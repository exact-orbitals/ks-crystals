module

public import ThermalCrystals.LocalOccupiedSpectralRows

/-! Measurable choice of the orbitals and the occupation probabilities of the trial state for a
finite family of functions whose Gram matrix is at most one and has trace `q`. -/

@[expose] public noncomputable section
open MeasureTheory Finset Matrix
namespace ThermalCrystals.Crowding

/-- An orthogonal matrix that diagonalizes the Gram matrix, its eigenvalues, and a distribution on
sets of `q` orbitals with these mean occupations can be chosen measurably. The normalized orbitals
of every set of positive probability are orthonormal. -/
theorem measurable_window_trial {X : Type} [MeasurableSpace X] {n : ℕ} (q : ℕ)
    (S : Lattice) (w : Fin n → X → Cell → ℝ)
    (mw : ∀ i, Measurable (Function.uncurry (w i)))
    (hw : ∀ t i, MemLp (w i t) 2 (cellMeasure S))
    (cap : ∀ t (c : Fin n → ℝ), (∫ θ, (∑ i, c i * w i t θ)^2 ∂cellMeasure S) ≤ ∑ i, (c i)^2)
    (mass : ∀ t, (windowGram S w t).trace = (q:ℝ)) :
    ∃ (Q : X → Matrix (Fin n) (Fin n) ℝ) (s : X → Fin n → ℝ)
      (P : (t : X) → CanonicalOccupations.PauliLaw (s t) q),
      (∀ I, Measurable (fun t => (P t).prob I)) ∧
      (∀ j, Measurable (Function.uncurry (normalizedWindowRow w Q s j))) ∧
      ∀ t, (Q t)ᵀ * Q t = 1 ∧ Q t * (Q t)ᵀ = 1 ∧
        (Q t)ᵀ * windowGram S w t * Q t = diagonal (s t) ∧
        ∀ I, 0 < (P t).prob I → I.card = q ∧ ∀ j k : I,
          (∫ θ, normalizedWindowRow w Q s j t θ * normalizedWindowRow w Q s k t θ ∂cellMeasure S) =
            if j=k then 1 else 0 := by
  obtain ⟨Q,mrot,spec⟩ := measurable_window_rotation S w mw
  let z := fun j t θ => ∑ i, Q t i j * w i t θ
  let s := fun t j => ∫ θ, z j t θ * z j t θ ∂cellMeasure S
  have ms (j) : Measurable (fun t => s t j) := measurable_window_gram S mrot j j
  have diag (t) : (Q t)ᵀ * windowGram S w t * Q t = diagonal (s t) := by
    ext i j
    by_cases eq : i=j
    · subst j
      exact (rotated_window_inner S w t (hw t) (Q t) i i).symm.trans (diagonal_apply_eq (s t) i).symm
    · rw [(spec t).2.2 i j eq,diagonal_apply_ne _ eq]
  have bounds t j : 0 ≤ s t j ∧ s t j ≤ 1 := by
    constructor
    · exact integral_nonneg fun _ => mul_self_nonneg _
    · have h := cap t (fun i => Q t i j)
      have one := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) (spec t).1
      simp [Matrix.mul_apply,← sq] at one
      simpa only [s,z,← sq,one] using h
  have total t : ∑ j, s t j = (q:ℝ) := by
    calc
      _ = (diagonal (s t)).trace := by simp [Matrix.trace]
      _ = ((Q t)ᵀ * windowGram S w t * Q t).trace := by rw [diag]
      _ = (Q t * (Q t)ᵀ * windowGram S w t).trace := by rw [Matrix.trace_mul_cycle]
      _ = _ := by rw [(spec t).2.1,one_mul,mass]
  let occ := fun t => (⟨s t,bounds t,total t⟩ : CanonicalOccupations.SectorOccupations (Fin n) q)
  have mo : Measurable occ := (Measurable.of_eval ms).subtype_mk
  obtain ⟨P,mP⟩ := CanonicalOccupations.measurable_pauli_law (ι:=Fin n) q
  refine ⟨Q,s,fun t => P (occ t),fun I => (mP I).comp mo,
    normalizedWindowRow_measurable w Q s ms mrot,?_⟩
  intro t
  refine ⟨(spec t).1,(spec t).2.1,diag t,?_⟩
  intro I pos
  let law := P (occ t)
  refine ⟨by by_contra ne; exact (ne_of_gt pos) (law.sector I ne),?_⟩
  exact normalizedWindowRow_occupied_inner S w t (hw t) Q s (diag t) law pos

end ThermalCrystals.Crowding
