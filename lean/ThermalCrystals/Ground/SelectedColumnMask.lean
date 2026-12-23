module

public import ThermalCrystals.Ground.RetainedTraceValue

/-!
# The one-hole mask through single selection

The one-hole smooth mask `b_δ` is a product over all `n` spectators of `holeFactor c δ`. Single
selection puts the first spectator at `y`, so the product splits into the scalar
`holeFactor c δ y` times the same product over the remaining `m` spectators:

* `nuclearCutoff`, `nuclearCutoffMask`: the product mask on two-tag columns;
* `prod_holeFactor_tagJoin`;
* `oneHoleSmoothSymbol_holdOneMore`;
* `holdOneMoreL2_oneHoleSmoothMask`: for almost every `y`,
  `𝒮(b_δ v)(y) = holeFactor c δ y • b'_δ (𝒮 v (y))`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

theorem prod_holeFactor_tagJoin {n m : ℕ} (hn : n = m + 1) (c : Cell) (δ : ℝ)
    (t : Cell × Fin 2) (q : Fin m → Cell × Fin 2) :
    ∏ i : Fin n, holeFactor c δ (tagJoin hn (t, q) i).1 =
      holeFactor c δ t.1 * ∏ i : Fin m, holeFactor c δ (q i).1 := by
  subst hn
  simp only [tagJoin_apply, Fin.cast_eq_self, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem oneHoleSmoothSymbol_holdOneMore {n m : ℕ} (hn : n = m + 1) (c : Cell) (δ : ℝ)
    (y : Cell) (p : TwoColumnIndex m) :
    oneHoleSmoothSymbol c δ n (holdOneMore hn (y, p)) =
      holeFactor c δ y * nuclearCutoff c δ m p := by
  unfold oneHoleSmoothSymbol holdOneMore nuclearCutoff
  exact prod_holeFactor_tagJoin hn c δ _ _

/-- **The one-hole mask through single selection.** -/
theorem holdOneMoreL2_oneHoleSmoothMask (S : Lattice) {n m : ℕ} (hn : n = m + 1) (c : Cell)
    (δ : ℝ) (v : ColumnSpace S n) :
    ∀ᵐ y ∂cellMeasure S,
      holdOneMoreL2 S hn (oneHoleSmoothMask S n c δ v) y =
        (holeFactor c δ y : ℂ) • nuclearCutoffMask S m c δ (holdOneMoreL2 S hn v y) := by
  have hmeas : ∀ w : ColumnSpace S n,
      StronglyMeasurable (Function.uncurry (holdOneMoreFun S hn w)) := fun w =>
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable w).comp_measurable (measurable_holdOneMore hn))
  have hslice : ∀ w : ColumnSpace S n,
      ∀ᵐ y ∂cellMeasure S, MemLp (holdOneMoreFun S hn w y) 2 (twoTagColumnMeasure S m) := by
    intro w
    refine ae_memLp_slice (hmeas w) ?_
    rw [Ground.lintegral_eNorm_sq_holdOneMoreFun S hn w]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
      (ENNReal.pow_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top))
  have hmapae : ∀ᵐ y ∂cellMeasure S, ∀ᵐ p ∂twoTagColumnMeasure S m,
      oneHoleSmoothMask S n c δ v (holdOneMore hn (y, p)) =
        (oneHoleSmoothSymbol c δ n (holdOneMore hn (y, p)) : ℂ) *
          v (holdOneMore hn (y, p)) :=
    ae_holdOneMore (S := S) hn
      (P := fun q => oneHoleSmoothMask S n c δ v q = (oneHoleSmoothSymbol c δ n q : ℂ) * v q)
      (oneHoleSmoothMask_coe S n c δ v)
  filter_upwards [hslice v, hslice (oneHoleSmoothMask S n c δ v), hmapae] with y hv hbv hmap
  apply Lp.ext
  have hR := spectatorMul'_coe (S := S) (measurable_nuclearCutoff c δ m)
    (abs_nuclearCutoff_le c δ m) (holdOneMoreL2 S hn v y)
  have e1 : ⇑(holdOneMoreL2 S hn (oneHoleSmoothMask S n c δ v) y) =ᵐ[twoTagColumnMeasure S m]
      holdOneMoreFun S hn (oneHoleSmoothMask S n c δ v) y := coeFn_curryL2 hbv
  have e2 : ⇑(holdOneMoreL2 S hn v y) =ᵐ[twoTagColumnMeasure S m] holdOneMoreFun S hn v y :=
    coeFn_curryL2 hv
  have e3 := Lp.coeFn_smul (holeFactor c δ y : ℂ) (nuclearCutoffMask S m c δ (holdOneMoreL2 S hn v y))
  filter_upwards [e1, e2, e3, hR, hmap] with p h1 h2 h3 h4 h5
  rw [h1, h3, Pi.smul_apply, nuclearCutoffMask, h4, h2]
  simp only [holdOneMoreFun, smul_eq_mul]
  rw [h5, oneHoleSmoothSymbol_holdOneMore]
  push_cast
  ring

end ThermalCrystals.Ground
