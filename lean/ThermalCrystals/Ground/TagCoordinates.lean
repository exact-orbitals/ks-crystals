module

public import ThermalCrystals.Ground.LocalJetRules
public import ThermalCrystals.Ground.TwoTagChartGradient

/-! # The two tag coordinates

A point `z` of the six-dimensional chart is a pair `(x, y)` of tag positions. The first three
letters differentiate in `x`, the last three in `y`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open ThermalCrystals.Ground.ColumnRegularity
namespace ThermalCrystals.Ground.LiftRegularity

/-- The first tag position. -/
def tagX : Euclid 6 →L[ℝ] Phys :=
  (ContinuousLinearMap.fst ℝ Phys Phys).comp jointTagCoords.toContinuousLinearMap

/-- The second tag position. -/
def tagY : Euclid 6 →L[ℝ] Phys :=
  (ContinuousLinearMap.snd ℝ Phys Phys).comp jointTagCoords.toContinuousLinearMap

/-- The letter of the `i`-th coordinate of the first tag. -/
abbrev letterX (i : Fin 3) : Fin 6 := Fin.castAdd 3 i

/-- The letter of the `i`-th coordinate of the second tag. -/
abbrev letterY (i : Fin 3) : Fin 6 := Fin.natAdd 3 i

/-- The product of two balls. -/
def tagBall (ρ σ : ℝ) : Set (Euclid 6) := {z | ‖tagX z‖ < ρ ∧ ‖tagY z‖ < σ}

/-- `m c`, for `c` of at most `N` letters, is the derivative of `m 0` in `U` along `c`, and is
bounded by `C`. -/
structure SmoothFamily {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (Euclid n)) (N : ℕ) (C : ℝ) (m : Multiset (Fin n) → Euclid n → E) : Prop where
  cont : ∀ c, c.card ≤ N → ContinuousOn (m c) U
  bound : ∀ c, c.card ≤ N → ∀ z ∈ U, ‖m c z‖ ≤ C
  deriv : ∀ i c, c.card < N → ∀ z ∈ U,
    HasDerivAt (fun t : ℝ => m c (z + t • EuclideanSpace.single i (1:ℝ))) (m (i ::ₘ c) z) 0

theorem tagX_apply (z : Euclid 6) (i : Fin 3) : tagX z i = z (letterX i) := rfl

theorem tagY_apply (z : Euclid 6) (i : Fin 3) : tagY z i = z (letterY i) := rfl

theorem tagX_single_letterX (i : Fin 3) :
    tagX (EuclideanSpace.single (letterX i) (1:ℝ)) = EuclideanSpace.single i 1 := by
  ext j
  simp only [tagX_apply, PiLp.single_apply, (Fin.castAdd_injective 3 3).eq_iff]

theorem tagX_single_letterY (i : Fin 3) :
    tagX (EuclideanSpace.single (letterY i) (1:ℝ)) = 0 := by
  ext j
  have ne : letterX j ≠ letterY i := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp only [tagX_apply, PiLp.single_apply, ne, ↓reduceIte, PiLp.zero_apply]

theorem tagY_single_letterY (i : Fin 3) :
    tagY (EuclideanSpace.single (letterY i) (1:ℝ)) = EuclideanSpace.single i 1 := by
  ext j
  simp only [tagY_apply, PiLp.single_apply, (Fin.natAdd_injective 3 3).eq_iff]

theorem tagY_single_letterX (i : Fin 3) :
    tagY (EuclideanSpace.single (letterX i) (1:ℝ)) = 0 := by
  ext j
  have ne : letterY j ≠ letterX i := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp only [tagY_apply, PiLp.single_apply, ne, ↓reduceIte, PiLp.zero_apply]

/-- Every letter is a letter of one of the two tags. -/
theorem letter_cases (i : Fin 6) : (∃ k, i = letterX k) ∨ ∃ k, i = letterY k := by
  by_cases h : i.val < 3
  · exact .inl ⟨⟨i, h⟩, rfl⟩
  · exact .inr ⟨⟨i - 3, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩

theorem isOpen_tagBall (ρ σ : ℝ) : IsOpen (tagBall ρ σ) :=
  (isOpen_lt tagX.continuous.norm continuous_const).inter
    (isOpen_lt tagY.continuous.norm continuous_const)

/-! ## The orders of a word in the two tags -/

/-- The number of letters of the first tag. -/
def orderX (c : Multiset (Fin 6)) : ℕ := c.countP fun i => i.val < 3

/-- The number of letters of the second tag. -/
def orderY (c : Multiset (Fin 6)) : ℕ := c.countP fun i => 3 ≤ i.val

@[simp] theorem orderX_zero : orderX 0 = 0 := rfl

@[simp] theorem orderY_zero : orderY 0 = 0 := rfl

@[simp] theorem orderX_cons_letterX (i : Fin 3) (c : Multiset (Fin 6)) :
    orderX (letterX i ::ₘ c) = orderX c + 1 :=
  Multiset.countP_cons_of_pos _ i.isLt

@[simp] theorem orderX_cons_letterY (i : Fin 3) (c : Multiset (Fin 6)) :
    orderX (letterY i ::ₘ c) = orderX c :=
  Multiset.countP_cons_of_neg _ (by simp only [Fin.val_natAdd]; omega)

@[simp] theorem orderY_cons_letterX (i : Fin 3) (c : Multiset (Fin 6)) :
    orderY (letterX i ::ₘ c) = orderY c :=
  Multiset.countP_cons_of_neg _ (by simp only [Fin.val_castAdd]; omega)

@[simp] theorem orderY_cons_letterY (i : Fin 3) (c : Multiset (Fin 6)) :
    orderY (letterY i ::ₘ c) = orderY c + 1 :=
  Multiset.countP_cons_of_pos _ (by simp only [Fin.val_natAdd]; omega)

theorem orderX_add (b c : Multiset (Fin 6)) : orderX (b + c) = orderX b + orderX c :=
  Multiset.countP_add _ _ _

theorem orderY_add (b c : Multiset (Fin 6)) : orderY (b + c) = orderY b + orderY c :=
  Multiset.countP_add _ _ _

theorem orderX_add_orderY (c : Multiset (Fin 6)) : orderX c + orderY c = c.card := by
  induction c using Multiset.induction_on with
  | empty => rfl
  | cons i c ih =>
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i <;>
      simp only [orderX_cons_letterX, orderY_cons_letterX, orderX_cons_letterY,
        orderY_cons_letterY, Multiset.card_cons] <;> omega

theorem exists_letterX {c : Multiset (Fin 6)} (h : orderX c ≠ 0) : ∃ i b, c = letterX i ::ₘ b := by
  obtain ⟨j, hj, lt⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hj
  exact ⟨⟨j, lt⟩, b, rfl⟩

theorem exists_letterY {c : Multiset (Fin 6)} (h : orderY c ≠ 0) : ∃ i b, c = letterY i ::ₘ b := by
  obtain ⟨j, hj, le⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hj
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases j
  · exact absurd k.isLt (not_lt.mpr le)
  · exact ⟨k, b, rfl⟩

/-- The words with at most `p` letters of the first tag and `q` of the second. -/
def tagOrder (p q : ℕ) : Set (Multiset (Fin 6)) := {c | orderX c ≤ p ∧ orderY c ≤ q}

theorem isLowerSet_tagOrder (p q : ℕ) : IsLowerSet (tagOrder p q) := fun _ _ le h =>
  ⟨(Multiset.countP_le_of_le _ le).trans h.1, (Multiset.countP_le_of_le _ le).trans h.2⟩

theorem zero_mem_tagOrder (p q : ℕ) : 0 ∈ tagOrder p q := ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem tagOrder_mono {p p' q q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') : tagOrder p q ⊆ tagOrder p' q' :=
  fun _ h => ⟨h.1.trans hp, h.2.trans hq⟩

end ThermalCrystals.Ground.LiftRegularity
