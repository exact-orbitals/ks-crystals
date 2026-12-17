import ThermalCrystals.LocalWindowTrialSelection
import ThermalCrystals.LocalWindowKineticBudget

/-! # Measurable canonical selection on the actual gated Fourier columns -/
noncomputable section
open MeasureTheory Matrix Finset
namespace ThermalCrystals.BlobBudget

abbrev WindowSlots {n : ℕ} (m : Fin n → ℕ) :=
  (i : Fin n) × ((windowModes (m i)) × Bool)

private def flat {n : ℕ} (m : Fin n → ℕ) := (Fintype.equivFin (WindowSlots m)).symm

def slotColumn {n : ℕ} (m : Fin n → ℕ) (S : Lattice) (u : Phys → ℝ) (a : Fin n → ℝ)
    (y : Fin n → Phys) (s : WindowSlots m) (θ : Cell) : ℝ :=
  let pair := cellWindowPair S u (a s.1) (4*a s.1) (y s.1) s.2.1 θ
  (Real.sqrt (m s.1:ℝ))⁻¹ * (if s.2.2 then pair.2 else pair.1)

def blockColumn {n : ℕ} (m : Fin n → ℕ) (S : Lattice) (u : Phys → ℝ) (a : Fin n → ℝ)
    (y : Fin n → Phys) (j : Fin (Fintype.card (WindowSlots m))) : Cell → ℝ :=
  slotColumn m S u a y (flat m j)

private theorem slots_sum {n : ℕ} (m : Fin n → ℕ) (f : WindowSlots m → ℝ) :
    ∑ s, f s = ∑ i, ∑ k : windowModes (m i), (f ⟨i,k,false⟩ + f ⟨i,k,true⟩) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,add_comm]

private theorem slot_cont {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {n : ℕ} (m : Fin n → ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys) (s : WindowSlots m) :
    Continuous (slotColumn m S u a y s) := by
  have h := cellWindowPair_smooth hu S (ha s.1) (4*a s.1) (y s.1) s.2.1
  unfold slotColumn
  cases b : s.2.2 <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] <;>
    exact continuous_const.mul (continuous_of_isSmoothCell (by first | exact h.1 | exact h.2))

private theorem slots_mass {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (small : ∀ i, a i ≤ greenInjectivityRadius S) (y : Fin n → Phys) :
    (∑ s : WindowSlots m, ∫ θ, (slotColumn m S u a y s θ)^2 ∂cellMeasure S) = n := by
  rw [slots_sum]
  have each i (k : windowModes (m i)) :
      (∫ θ, (slotColumn m S u a y ⟨i,k,false⟩ θ)^2 ∂cellMeasure S) +
      (∫ θ, (slotColumn m S u a y ⟨i,k,true⟩ θ)^2 ∂cellMeasure S) = (m i:ℝ)⁻¹ := by
    let w := fun b : Bool => slotColumn m S u a y ⟨i,k,b⟩
    have int b : Integrable (fun θ => (w b θ)^2) (cellMeasure S) :=
      ((slot_cont hu S m a ha y ⟨i,k,b⟩).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_add (int false) (int true)]
    simp only [w,slotColumn,Bool.false_eq_true,ite_false,ite_true,mul_pow,← mul_add,integral_const_mul,
      cellWindowPair_mass hu S (ha i) (small i),mul_one,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [each]
  simp [Fintype.card_coe,windowModes_card,show ∀ i, (m i:ℝ) ≠ 0 from fun i => by exact_mod_cast Nat.ne_zero_of_lt (hm i)]

private theorem slots_cap {u : Phys → ℝ} (hu : UnitBlob u) {U : ℝ} (bound : ∀ z, |u z| ≤ U)
    (S : Lattice) {n : ℕ} (m : Fin n → ℕ) (a : Fin n → ℝ) (y : Fin n → Phys)
    {r K B D c₀ : ℝ} (h : GatedRadii a r K B D c₀) (small : ∀ i, a i ≤ greenInjectivityRadius S)
    (alloc : blobModeCount (max 1 (64*U^2)) (fun i => (a i)^(-(6/5):ℝ)) = m)
    (v : WindowSlots m → ℝ) :
    (∫ θ, (∑ s, v s * slotColumn m S u a y s θ)^2 ∂cellMeasure S) ≤ ∑ s, (v s)^2 := by
  classical
  let c (i) (k : Fin 3 → ℤ) : ℂ :=
    if hk : k ∈ windowModes (m i) then ⟨v ⟨i,⟨k,hk⟩,false⟩,-v ⟨i,⟨k,hk⟩,true⟩⟩ else 0
  have cap := h.window_contraction hu bound S y small c
  dsimp only at cap
  rw [alloc] at cap
  have one (i) θ : (Real.sqrt (m i:ℝ))⁻¹ * windowSynthesis S u (a i) (y i) (windowModes (m i)) (c i) θ =
      ∑ k : windowModes (m i), (v ⟨i,k,false⟩*slotColumn m S u a y ⟨i,k,false⟩ θ +
                                 v ⟨i,k,true⟩*slotColumn m S u a y ⟨i,k,true⟩ θ) := by
    rw [windowSynthesis_columns hu S (h.pos i) (small i),mul_sum,← sum_attach]
    apply sum_congr rfl
    intro k _
    simp [slotColumn,c,k.property]
    ring
  have two (i) : (∑ k ∈ windowModes (m i), ‖c i k‖^2) =
      ∑ k : windowModes (m i), ((v ⟨i,k,false⟩)^2+(v ⟨i,k,true⟩)^2) := by
    rw [← sum_attach]
    apply sum_congr rfl
    intro k _
    rw [← Complex.normSq_eq_norm_sq]
    simp [c,k.property,Complex.normSq_apply,sq]
  simp_rw [one,two] at cap
  simpa only [slots_sum] using cap

/-- On each fixed mode-count stratum of the old configuration, select the
actual measurable normalized rows and canonical probability law together.
The Pauli cap and the particle count follow from the physical windows. -/
theorem measurable_gated_window_trial {X : Type} [MeasurableSpace X] {u : Phys → ℝ}
    (hu : UnitBlob u) {U : ℝ} (bound : ∀ z, |u z| ≤ U) (S : Lattice)
    {n : ℕ} (m : Fin n → ℕ) (a : X → Fin n → ℝ) (y : X → Fin n → Phys)
    (ma : ∀ i, Measurable (fun t => a t i)) (my : ∀ i, Measurable (fun t => y t i))
    {r K B D c₀ : ℝ} (h : ∀ t, GatedRadii (a t) r K B D c₀)
    (small : ∀ t i, a t i ≤ greenInjectivityRadius S)
    (alloc : ∀ t, blobModeCount (max 1 (64*U^2)) (fun i => (a t i)^(-(6/5):ℝ)) = m) :
    let d := Fintype.card (WindowSlots m)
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
    let z := flat m j
    have pair := measurable_cellWindowPair (X:=X × Cell) S hu.root_test.1.continuous.measurable
      ((ma z.1).comp measurable_fst) (((ma z.1).comp measurable_fst).const_mul 4)
      ((my z.1).comp measurable_fst) measurable_snd z.2.1
    change Measurable (fun v : X × Cell => slotColumn m S u (a v.1) (y v.1) z v.2)
    unfold slotColumn
    cases b : z.2.2 <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] <;>
      exact measurable_const.mul (by first | exact pair.fst | exact pair.snd)
  · intro t i
    have hc := slot_cont hu S m (a t) (h t).pos (y t) (flat m i)
    exact hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  · intro t v
    let v' : WindowSlots m → ℝ := fun z => v ((flat m).symm z)
    have hs := slots_cap hu bound S m (a t) (y t) (h t) (small t) (alloc t) v'
    let e := flat m
    have left θ : ∑ j, v j*w j t θ = ∑ z, v' z*slotColumn m S u (a t) (y t) z θ := by
      rw [← Equiv.sum_comp e]
      simp [v',e,w,blockColumn] <;> rfl
    simp_rw [left]
    exact hs.trans_eq (Equiv.sum_comp e (fun z => (v' z)^2) |>.symm.trans (by simp [v',e] <;> rfl))
  · intro t
    have low := ((h t).fourier_window_budget (max 1 (64*U^2)) (le_max_left _ _)).1
    rw [alloc t] at low
    change (∑ j, ∫ θ, w j t θ * w j t θ ∂cellMeasure S) = n
    simp only [← sq]
    exact (Equiv.sum_comp (flat m) (fun z => ∫ θ, (slotColumn m S u (a t) (y t) z θ)^2 ∂cellMeasure S)).trans
      (slots_mass hu S m low (a t) (h t).pos (small t) (y t))

/-- The finite blocks used by the canonical selection are a measurable
countable partition even for arbitrarily small configuration-dependent widths. -/
theorem measurable_mode_stratum {X : Type*} [MeasurableSpace X] {n : ℕ}
    (a : X → Fin n → ℝ) (ha : ∀ i, Measurable (fun t => a t i)) (A : ℝ)
    (m : Fin n → ℕ) :
    MeasurableSet {t | blobModeCount A (fun i => (a t i)^(-(6/5):ℝ)) = m} := by
  have hw i : Measurable (fun t => (a t i)^(-(6/5):ℝ)) := (ha i).pow_const _
  have hsum := Finset.measurable_sum univ (fun i _ => hw i)
  have hc : Measurable (Nat.ceil : ℝ → ℕ) := Nat.ceil_mono.measurable
  exact measurableSet_eq_fun (Measurable.of_eval fun i =>
    hc.comp ((hsum.const_mul A).div (hw i))) measurable_const

theorem blockColumn_continuous {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice) {n : ℕ}
    (m : Fin n → ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys)
    (j : Fin (Fintype.card (WindowSlots m))) :
    Continuous (blockColumn m S u a y j) := slot_cont hu S m a ha y (flat m j)

theorem blockColumn_sum_squares {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice) {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (small : ∀ i, a i ≤ greenInjectivityRadius S) (y : Fin n → Phys) (θ : Cell) :
    (∑ j, (blockColumn m S u a y j θ)^2) =
      ∑ i, periodizedSmear S (fun x => (blobRoot u (a i) (y i) x)^2) θ := by
  rw [show (∑ j, (blockColumn m S u a y j θ)^2) = _ from
    Equiv.sum_comp (flat m) (fun z => (slotColumn m S u a y z θ)^2),slots_sum]
  apply sum_congr rfl
  intro i _
  have ne : (m i:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt (hm i)
  simp only [slotColumn,Bool.false_eq_true,ite_false,ite_true,mul_pow,← mul_add,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),cellWindowPair_density hu S (ha i) (small i)]
  simp [Fintype.card_coe,windowModes_card,← mul_assoc,ne]

end ThermalCrystals.BlobBudget
