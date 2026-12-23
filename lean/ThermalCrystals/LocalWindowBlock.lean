module

public import ThermalCrystals.LocalWindowTrialSelection
public import ThermalCrystals.LocalWindowKineticBound

/-! Orbitals and occupation probabilities of the trial state for fixed numbers of Fourier modes,
chosen measurably in the configuration. -/

@[expose] public noncomputable section
open MeasureTheory Matrix Finset
namespace ThermalCrystals.Crowding

/-- The index of a localized Fourier mode: an electron, a frequency, and cosine or sine. -/
abbrev WindowModeIndex {n : ℕ} (m : Fin n → ℕ) :=
  (i : Fin n) × ((windowModes (m i)) × Bool)

/-- An enumeration of the localized Fourier modes. -/
def windowModeEquiv {n : ℕ} (m : Fin n → ℕ) := (Fintype.equivFin (WindowModeIndex m)).symm

/-- The localized cosine or sine of the `i`-th electron, divided by the square root of its number
of modes. -/
def windowModeColumn {n : ℕ} (m : Fin n → ℕ) (S : Lattice) (u : Phys → ℝ) (a : Fin n → ℝ)
    (y : Fin n → Phys) (s : WindowModeIndex m) (θ : Cell) : ℝ :=
  let pair := cellWindowPair S u (a s.1) (4*a s.1) (y s.1) s.2.1 θ
  (Real.sqrt (m s.1:ℝ))⁻¹ * (if s.2.2 then pair.2 else pair.1)

/-- The same functions, enumerated by natural numbers. -/
def blockColumn {n : ℕ} (m : Fin n → ℕ) (S : Lattice) (u : Phys → ℝ) (a : Fin n → ℝ)
    (y : Fin n → Phys) (j : Fin (Fintype.card (WindowModeIndex m))) : Cell → ℝ :=
  windowModeColumn m S u a y (windowModeEquiv m j)

private theorem sum_windowModes {n : ℕ} (m : Fin n → ℕ) (f : WindowModeIndex m → ℝ) :
    ∑ s, f s = ∑ i, ∑ k : windowModes (m i), (f ⟨i,k,false⟩ + f ⟨i,k,true⟩) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp [add_comm]

private theorem windowModeColumn_continuous {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {n : ℕ} (m : Fin n → ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys) (s : WindowModeIndex m) :
    Continuous (windowModeColumn m S u a y s) := by
  have h := cellWindowPair_smooth hu S (ha s.1) (4*a s.1) (y s.1) s.2.1
  unfold windowModeColumn
  cases b : s.2.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    exact continuous_const.mul (continuous_of_isSmoothCell (by first | exact h.1 | exact h.2))

private theorem windowMode_mass {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (small : ∀ i, a i ≤ greenInjectivityRadius S) (y : Fin n → Phys) :
    (∑ s : WindowModeIndex m, ∫ θ, (windowModeColumn m S u a y s θ)^2 ∂cellMeasure S) = n := by
  rw [sum_windowModes]
  have each i (k : windowModes (m i)) :
      (∫ θ, (windowModeColumn m S u a y ⟨i,k,false⟩ θ)^2 ∂cellMeasure S) +
      (∫ θ, (windowModeColumn m S u a y ⟨i,k,true⟩ θ)^2 ∂cellMeasure S) = (m i:ℝ)⁻¹ := by
    let w := fun b : Bool => windowModeColumn m S u a y ⟨i,k,b⟩
    have int b : Integrable (fun θ => (w b θ)^2) (cellMeasure S) :=
      ((windowModeColumn_continuous hu S m a ha y ⟨i,k,b⟩).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_add (int false) (int true)]
    simp only [w,windowModeColumn,Bool.false_eq_true,ite_false,ite_true,mul_pow,← mul_add,integral_const_mul,
      cellWindowPair_mass hu S (ha i) (small i),mul_one,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [each]
  simp [windowModes_card,show ∀ i, (m i:ℝ) ≠ 0 from fun i => by exact_mod_cast Nat.ne_zero_of_lt (hm i)]

private theorem abs_windowModeColumn_le {u : Phys → ℝ} (hu : UnitBump u) {U : ℝ} (bound : ∀ z, |u z| ≤ U)
    (S : Lattice) {n : ℕ} (m : Fin n → ℕ) (a : Fin n → ℝ) (y : Fin n → Phys)
    (h : ∀ i, 0 < a i) (small : ∀ i, a i ≤ greenInjectivityRadius S)
    (alloc : bumpModeCount (max 1 (64*U^2)) (fun i => (a i)^(-(6/5):ℝ)) = m)
    (v : WindowModeIndex m → ℝ) :
    (∫ θ, (∑ s, v s * windowModeColumn m S u a y s θ)^2 ∂cellMeasure S) ≤ ∑ s, (v s)^2 := by
  classical
  let c (i) (k : Fin 3 → ℤ) : ℂ :=
    if hk : k ∈ windowModes (m i) then ⟨v ⟨i,⟨k,hk⟩,false⟩,-v ⟨i,⟨k,hk⟩,true⟩⟩ else 0
  have cap := window_contraction hu bound S h y small c
  dsimp only at cap
  rw [alloc] at cap
  have one (i) θ : (Real.sqrt (m i:ℝ))⁻¹ * windowSynthesis S u (a i) (y i) (windowModes (m i)) (c i) θ =
      ∑ k : windowModes (m i), (v ⟨i,k,false⟩*windowModeColumn m S u a y ⟨i,k,false⟩ θ +
                                 v ⟨i,k,true⟩*windowModeColumn m S u a y ⟨i,k,true⟩ θ) := by
    rw [windowSynthesis_columns hu S (h i) (small i),mul_sum,← sum_attach]
    apply sum_congr rfl
    intro k _
    simp [windowModeColumn,c,k.property]
    ring
  have two (i) : (∑ k ∈ windowModes (m i), ‖c i k‖^2) =
      ∑ k : windowModes (m i), ((v ⟨i,k,false⟩)^2+(v ⟨i,k,true⟩)^2) := by
    rw [← sum_attach]
    apply sum_congr rfl
    intro k _
    rw [← Complex.normSq_eq_norm_sq]
    simp [c,k.property,Complex.normSq_apply,sq]
  simp_rw [one,two] at cap
  simpa only [sum_windowModes] using cap

/-- For fixed numbers of modes, an orthogonal matrix that diagonalizes the Gram matrix of the
localized modes and a distribution with its eigenvalues as mean occupations can be chosen
measurably. Every set of positive probability has `n` orthonormal orbitals. -/
theorem measurable_slater_trial {X : Type} [MeasurableSpace X] {u : Phys → ℝ}
    (hu : UnitBump u) {U : ℝ} (bound : ∀ z, |u z| ≤ U) (S : Lattice)
    {n : ℕ} (m : Fin n → ℕ) (a : X → Fin n → ℝ) (y : X → Fin n → Phys)
    (ma : ∀ i, Measurable (fun t => a t i)) (my : ∀ i, Measurable (fun t => y t i))
    (h : ∀ t i, 0 < a t i)
    (small : ∀ t i, a t i ≤ greenInjectivityRadius S)
    (alloc : ∀ t, bumpModeCount (max 1 (64*U^2)) (fun i => (a t i)^(-(6/5):ℝ)) = m) :
    let d := Fintype.card (WindowModeIndex m)
    let w := fun j t => blockColumn m S u (a t) (y t) j
    ∃ (Q : X → Matrix (Fin d) (Fin d) ℝ) (s : X → Fin d → ℝ)
      (P : (t : X) → CanonicalOccupations.PauliLaw (s t) n),
      (∀ I, Measurable (fun t => (P t).prob I)) ∧
      (∀ j, Measurable (Function.uncurry (normalizedWindowRow w Q s j))) ∧
      ∀ t, (Q t)ᵀ * Q t = 1 ∧ Q t * (Q t)ᵀ = 1 ∧
        (Q t)ᵀ * windowGram S w t * Q t = diagonal (s t) ∧
        ∀ I, 0 < (P t).prob I → I.card = n ∧ ∀ j k : I,
          (∫ θ, normalizedWindowRow w Q s j t θ * normalizedWindowRow w Q s k t θ ∂cellMeasure S) =
            if j=k then 1 else 0 := by
  intro d w
  apply measurable_window_trial
  · intro j
    let z := windowModeEquiv m j
    have pair := measurable_cellWindowPair (X:=X × Cell) S hu.root_test.1.continuous.measurable
      ((ma z.1).comp measurable_fst) (((ma z.1).comp measurable_fst).const_mul 4)
      ((my z.1).comp measurable_fst) measurable_snd z.2.1
    change Measurable (fun v : X × Cell => windowModeColumn m S u (a v.1) (y v.1) z v.2)
    unfold windowModeColumn
    cases b : z.2.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      exact measurable_const.mul (by first | exact pair.fst | exact pair.snd)
  · intro t i
    have hc := windowModeColumn_continuous hu S m (a t) (h t) (y t) (windowModeEquiv m i)
    exact hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  · intro t v
    let v' : WindowModeIndex m → ℝ := fun z => v ((windowModeEquiv m).symm z)
    have hs := abs_windowModeColumn_le hu bound S m (a t) (y t) (h t) (small t) (alloc t) v'
    let e := windowModeEquiv m
    have left θ : ∑ j, v j*w j t θ = ∑ z, v' z*windowModeColumn m S u (a t) (y t) z θ := by
      rw [← Equiv.sum_comp e]
      simp [v',e,w,blockColumn]; rfl
    simp_rw [left]
    exact hs.trans_eq (Equiv.sum_comp e (fun z => (v' z)^2) |>.symm.trans (by simp [v',e]; rfl))
  · intro t
    have low := (bump_mode_allocation (max 1 (64*U^2)) (le_max_left _ _) (fun i => (a t i)^(-(6/5):ℝ))
      (fun i => Real.rpow_pos_of_pos (h t i) _)).1
    rw [alloc t] at low
    change (∑ j, ∫ θ, w j t θ * w j t θ ∂cellMeasure S) = n
    simp only [← sq]
    exact (Equiv.sum_comp (windowModeEquiv m) (fun z => ∫ θ, (windowModeColumn m S u (a t) (y t) z θ)^2 ∂cellMeasure S)).trans
      (windowMode_mass hu S m low (a t) (h t) (small t) (y t))

/-- The configurations with given numbers of modes form a measurable set. -/
theorem measurable_mode_stratum {X : Type*} [MeasurableSpace X] {n : ℕ}
    (a : X → Fin n → ℝ) (ha : ∀ i, Measurable (fun t => a t i)) (A : ℝ)
    (m : Fin n → ℕ) :
    MeasurableSet {t | bumpModeCount A (fun i => (a t i)^(-(6/5):ℝ)) = m} := by
  have hw i : Measurable (fun t => (a t i)^(-(6/5):ℝ)) := (ha i).pow_const _
  have hsum := Finset.measurable_sum univ (fun i _ => hw i)
  have hc : Measurable (Nat.ceil : ℝ → ℕ) := Nat.ceil_mono.measurable
  exact measurableSet_eq_fun (Measurable.of_eval fun i =>
    hc.comp ((hsum.const_mul A).div (hw i))) measurable_const

theorem blockColumn_continuous {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice) {n : ℕ}
    (m : Fin n → ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys)
    (j : Fin (Fintype.card (WindowModeIndex m))) :
    Continuous (blockColumn m S u a y j) := windowModeColumn_continuous hu S m a ha y (windowModeEquiv m j)

/-- The sum of the squares of all these functions is the sum of the periodized bumps. -/
theorem blockColumn_sum_squares {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice) {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (small : ∀ i, a i ≤ greenInjectivityRadius S) (y : Fin n → Phys) (θ : Cell) :
    (∑ j, (blockColumn m S u a y j θ)^2) =
      ∑ i, periodizedSmear S (fun x => (bumpRoot u (a i) (y i) x)^2) θ := by
  rw [show (∑ j, (blockColumn m S u a y j θ)^2) = _ from
    Equiv.sum_comp (windowModeEquiv m) (fun z => (windowModeColumn m S u a y z θ)^2),sum_windowModes]
  apply sum_congr rfl
  intro i _
  have ne : (m i:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt (hm i)
  simp only [windowModeColumn,Bool.false_eq_true,ite_false,ite_true,mul_pow,← mul_add,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),cellWindowPair_density hu S (ha i) (small i)]
  simp [windowModes_card,ne]

end ThermalCrystals.Crowding
