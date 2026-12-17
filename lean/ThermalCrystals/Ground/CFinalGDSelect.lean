import ThermalCrystals.Ground.CFinalGDTrace

/-!
# The one-hole mask through single selection

The one-hole smooth mask `b_δ` is a product over all `n` spectators of `holeFactor c δ`. Single
selection promotes the first spectator to the position `y`, so the product splits into the scalar
`holeFactor c δ y` times the same product over the remaining `m` spectators:

* `oneHoleSymbol'`, `oneHoleMask'`: the product mask on two-tag columns;
* `prod_holeFactor_tagJoin`;
* `oneHoleSmoothSymbol_singleSelectionMap`;
* `singleSelection_oneHoleSmoothMask`: for almost every `y`,
  `𝒮(b_δ v)(y) = holeFactor c δ y • b'_δ (𝒮 v (y))`.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The one-hole product symbol on two-tag indices. -/
def oneHoleSymbol' (c : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) : ℝ :=
  ∏ i : Fin m, holeFactor c δ (p.2.2.2 i).1

theorem measurable_oneHoleSymbol' (c : Cell) (δ : ℝ) (m : ℕ) :
    Measurable (oneHoleSymbol' c δ m) := by
  unfold oneHoleSymbol'
  exact Finset.measurable_prod _ fun i _ =>
    (continuous_holeFactor c δ).measurable.comp (measurable_fst.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem oneHoleSymbol'_nonneg (c : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) :
    0 ≤ oneHoleSymbol' c δ m p :=
  Finset.prod_nonneg fun _ _ => (holeFactor_mem c δ _).1

theorem oneHoleSymbol'_le_one (c : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) :
    oneHoleSymbol' c δ m p ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (holeFactor_mem c δ _).1) fun _ _ => (holeFactor_mem c δ _).2

theorem abs_oneHoleSymbol'_le_one (c : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) :
    |oneHoleSymbol' c δ m p| ≤ 1 := by
  rw [abs_of_nonneg (oneHoleSymbol'_nonneg c δ m p)]; exact oneHoleSymbol'_le_one c δ m p

/-- The one-hole product mask on two-tag columns. -/
def oneHoleMask' (S : Lattice) (m : ℕ) (c : Cell) (δ : ℝ) :
    ColumnSpace' S m →L[ℂ] ColumnSpace' S m :=
  spectatorMul' S m (oneHoleSymbol' c δ m)

theorem prod_holeFactor_tagJoin {n m : ℕ} (hn : n = m + 1) (c : Cell) (δ : ℝ)
    (t : Cell × Fin 2) (q : Fin m → Cell × Fin 2) :
    ∏ i : Fin n, holeFactor c δ (tagJoin hn (t, q) i).1 =
      holeFactor c δ t.1 * ∏ i : Fin m, holeFactor c δ (q i).1 := by
  subst hn
  simp only [tagJoin_apply, Fin.cast_eq_self, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem oneHoleSmoothSymbol_singleSelectionMap {n m : ℕ} (hn : n = m + 1) (c : Cell) (δ : ℝ)
    (y : Cell) (p : ColumnIndex' m) :
    oneHoleSmoothSymbol c δ n (singleSelectionMap hn (y, p)) =
      holeFactor c δ y * oneHoleSymbol' c δ m p := by
  unfold oneHoleSmoothSymbol singleSelectionMap oneHoleSymbol'
  exact prod_holeFactor_tagJoin hn c δ _ _

/-- **The one-hole mask through single selection.** -/
theorem singleSelection_oneHoleSmoothMask (S : Lattice) {n m : ℕ} (hn : n = m + 1) (c : Cell)
    (δ : ℝ) (v : ColumnSpace S n) :
    ∀ᵐ y ∂cellMeasure S,
      singleSelection S hn (oneHoleSmoothMask S n c δ v) y =
        (holeFactor c δ y : ℂ) • oneHoleMask' S m c δ (singleSelection S hn v y) := by
  have hmeas : ∀ w : ColumnSpace S n,
      StronglyMeasurable (Function.uncurry (singleSelectionFun S hn w)) := fun w =>
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable w).comp_measurable (measurable_singleSelectionMap hn))
  have hslice : ∀ w : ColumnSpace S n,
      ∀ᵐ y ∂cellMeasure S, MemLp (singleSelectionFun S hn w y) 2 (columnMeasure' S m) := by
    intro w
    refine ae_memLp_slice (hmeas w) ?_
    rw [Ground.lintegral_eNorm_sq_singleSelectionFun S hn w]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
      (ENNReal.pow_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top))
  have hmapae : ∀ᵐ y ∂cellMeasure S, ∀ᵐ p ∂columnMeasure' S m,
      oneHoleSmoothMask S n c δ v (singleSelectionMap hn (y, p)) =
        (oneHoleSmoothSymbol c δ n (singleSelectionMap hn (y, p)) : ℂ) *
          v (singleSelectionMap hn (y, p)) :=
    ae_singleSelectionMap (S := S) hn
      (P := fun q => oneHoleSmoothMask S n c δ v q = (oneHoleSmoothSymbol c δ n q : ℂ) * v q)
      (oneHoleSmoothMask_coe S n c δ v)
  filter_upwards [hslice v, hslice (oneHoleSmoothMask S n c δ v), hmapae] with y hv hbv hmap
  apply Lp.ext
  have hR := spectatorMul'_coe (S := S) (measurable_oneHoleSymbol' c δ m)
    (abs_oneHoleSymbol'_le_one c δ m) (singleSelection S hn v y)
  have e1 : ⇑(singleSelection S hn (oneHoleSmoothMask S n c δ v) y) =ᵐ[columnMeasure' S m]
      singleSelectionFun S hn (oneHoleSmoothMask S n c δ v) y := coeFn_curryL2 hbv
  have e2 : ⇑(singleSelection S hn v y) =ᵐ[columnMeasure' S m] singleSelectionFun S hn v y :=
    coeFn_curryL2 hv
  have e3 := Lp.coeFn_smul (holeFactor c δ y : ℂ) (oneHoleMask' S m c δ (singleSelection S hn v y))
  filter_upwards [e1, e2, e3, hR, hmap] with p h1 h2 h3 h4 h5
  rw [h1, h3, Pi.smul_apply, oneHoleMask', h4, h2]
  simp only [singleSelectionFun, smul_eq_mul]
  rw [h5, oneHoleSmoothSymbol_singleSelectionMap]
  push_cast
  ring

end ThermalCrystals.Ground
