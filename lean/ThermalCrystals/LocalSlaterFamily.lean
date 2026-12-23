module

public import ThermalCrystals.LocalWindowBlock

/-! Measurable choice of the orbitals and the occupation probabilities of the trial state, for all
possible numbers of Fourier modes together. For each configuration exactly one choice of the
numbers of modes is used. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Matrix
namespace ThermalCrystals.Crowding
/-- An enumeration of the localized Fourier modes of all electrons, for given numbers of modes. -/
abbrev WindowRowIndex {n : ℕ} (m : Fin n → ℕ) := Fin (Fintype.card (WindowModeIndex m))

/-- There are orbitals and probabilities of sets of occupied orbitals, measurable in the
configuration, such that the orbitals diagonalize the Gram matrix of the localized Fourier modes,
the probabilities have its eigenvalues as mean occupations, and every set of positive probability
has `n` orthonormal orbitals. -/
theorem measurable_slater_family {X : Type} [MeasurableSpace X] {u : Phys → ℝ} (hu : UnitBump u)
    {U : ℝ} (bound : ∀ z, |u z| ≤ U) (S : Lattice) {n : ℕ}
    (a : X → Fin n → ℝ) (y : X → Fin n → Phys)
    (ma : ∀ i, Measurable (fun t => a t i)) (my : ∀ i, Measurable (fun t => y t i))
    (h : ∀ t i, 0 < a t i)
    (small : ∀ t i, a t i ≤ greenInjectivityRadius S) :
    let alloc := fun t => bumpModeCount (max 1 (64*U^2)) (fun i => (a t i)^(-(6/5):ℝ))
    ∃ (p : (m : Fin n → ℕ) → Finset (WindowRowIndex m) → X → ℝ)
      (f : (m : Fin n → ℕ) → WindowRowIndex m → X → Cell → ℝ),
      (∀ m I, Measurable (p m I)) ∧ (∀ m j, Measurable (Function.uncurry (f m j))) ∧
      (∀ t m, alloc t ≠ m → (∀ I, p m I t = 0) ∧ ∀ j θ, f m j t θ = 0) ∧
      ∀ t, let m := alloc t
           let w := fun j t' => blockColumn m S u (a t') (y t') j
           ∃ (Q : Matrix (WindowRowIndex m) (WindowRowIndex m) ℝ) (s : WindowRowIndex m → ℝ)
             (P : CanonicalOccupations.PauliLaw s n),
             (∀ I, P.prob I = p m I t) ∧ Qᵀ*Q=1 ∧ Q*Qᵀ=1 ∧ Qᵀ*windowGram S w t*Q=diagonal s ∧
             (∀ j, f m j t = normalizedWindowRow w (fun _ => Q) (fun _ => s) j t) ∧
             (∀ j, Continuous (f m j t)) ∧
             ∀ I, 0 < p m I t → I.card=n ∧ ∀ j k : I,
               (∫ θ, f m j t θ*f m k t θ ∂cellMeasure S) = if j=k then 1 else 0 := by
  classical
  intro alloc
  let T (m) := {t : X // alloc t=m}
  have rel (m : Fin n → ℕ) := measurable_slater_trial (X:=T m) hu bound S m
    (fun t => a t.val) (fun t => y t.val)
    (fun i => (ma i).comp measurable_subtype_coe) (fun i => (my i).comp measurable_subtype_coe)
    (fun t => h t.val) (fun t => small t.val) (fun t => t.property)
  choose Q s P mp mf spec using rel
  let w m := fun j (t : T m) => blockColumn m S u (a t.val) (y t.val) j
  let p := fun m I (t : X) => if ht : alloc t=m then (P m ⟨t,ht⟩).prob I else 0
  let f := fun m j (t : X) θ => if ht : alloc t=m then
    normalizedWindowRow (w m) (Q m) (s m) j ⟨t,ht⟩ θ else 0
  have hm (m : Fin n → ℕ) : MeasurableSet {t | alloc t=m} := measurable_mode_stratum a ma _ _
  refine ⟨p,f,fun m I => (mp m I).dite measurable_const (hm m),?_,?_,?_⟩
  · intro m j
    have em : MeasurableSet {v : X × Cell | alloc v.1=m} := measurable_fst (hm m)
    let z := fun v : {v : X × Cell // alloc v.1=m} => ((⟨v.val.1,v.property⟩ : T m),v.val.2)
    have mz : Measurable z :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe)
    exact ((mf m j).comp mz).dite measurable_const em
  · intro t m ne
    exact ⟨fun I => dite_eq_right ne,fun j θ => dite_eq_right ne⟩
  · intro t m w₀
    let x : T m := ⟨t,rfl⟩
    have rx (j) : f m j t = normalizedWindowRow (w m) (Q m) (s m) j x := by
      ext θ; exact dite_eq_left rfl
    have px I : p m I t = (P m x).prob I := dite_eq_left rfl
    refine ⟨Q m x,s m x,P m x,fun I => (px I).symm,(spec m x).1,(spec m x).2.1,
      (spec m x).2.2.1,rx,?_,?_⟩
    · intro j
      rw [rx]
      change Continuous (fun θ => (Real.sqrt (s m x j))⁻¹ * ∑ i, Q m x i j * blockColumn m S u (a t) (y t) i θ)
      apply Continuous.mul continuous_const
      exact continuous_finsetSum univ fun i _ => (blockColumn_continuous hu S m (a t) (h t) (y t) i).const_mul _
    · intro I pos
      rw [px] at pos
      simpa only [rx] using (spec m x).2.2.2 I pos

end ThermalCrystals.Crowding
