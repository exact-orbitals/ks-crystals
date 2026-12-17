import ThermalCrystals.Ground.TwoHoleLiftStatements

/-!
# Nested smooth two-hole masks (mask identity)

The smooth two-hole mask at scale `δ` equals `1` wherever every spectator keeps distance at least
`4 δ` from both holes (`twoHoleSmooth_eq_one`), and the mask at scale `δ'` vanishes unless every
spectator keeps distance at least `2 δ'` (`twoHoleSmooth_eq_zero`). For `2 δ ≤ δ'` the mask at
`δ'` is therefore supported where the mask at `δ` is `1`, and the product of the two is the mask
at `δ'`.

* `twoHoleSmooth_mul_of_two_le`: `smooth δ' · smooth δ = smooth δ'` pointwise for `0 < δ` and
  `2 δ ≤ δ'`.
* `twoHoleSmoothMask_comp_of_two_le`, `twoHoleSmoothMask_comp_of_two_le'`: the same identity for
  the mask operators on `ColumnSpace' S n`, in either order.
* `GroundCell.twoHolePhysicalSmoothMask_comp_of_two_le` (and `'`): the physical masks of
  `GroundCell M l hl`, whose reduced scales are the physical ones divided by `l`.
* `GroundCell.twoHolePhysicalSmoothMask_eight_comp`: `J₀ ∘ J_δ = J₀` for `J₀` the `8 δ` mask.
-/

noncomputable section
open MeasureTheory Set

namespace ThermalCrystals.Ground

/-- For `0 < δ` and `2 δ ≤ δ'`, the smooth mask at `δ'` times the smooth mask at `δ` is the smooth
mask at `δ'`. -/
theorem twoHoleSmooth_mul_of_two_le {c R : Cell} {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : 2 * δ ≤ δ')
    {n : ℕ} (p : ColumnIndex' n) :
    twoHoleSmooth c R δ' n p * twoHoleSmooth c R δ n p = twoHoleSmooth c R δ' n p := by
  have hδ' : 0 < δ' := by linarith
  rcases twoHoleSymbol_mem c R δ' n p with h | h
  · rw [twoHoleSmooth_eq_zero hδ' h, zero_mul]
  · have hmem : p ∈ twoHoleSupport c R δ' n := by
      by_contra hn
      simp [twoHoleSymbol, hn] at h
    have hmem2 : p ∈ twoHoleSupport c R (2 * δ) n := fun i =>
      ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
    have h2 : twoHoleSymbol c R (2 * δ) n p = 1 := by
      simp [twoHoleSymbol, hmem2]
    rw [twoHoleSmooth_eq_one hδ h2, mul_one]

/-- For `0 < δ` and `2 δ ≤ δ'`, the mask at `δ'` absorbs the mask at `δ` applied first. -/
theorem twoHoleSmoothMask_comp_of_two_le (S : Lattice) (n : ℕ) (c R : Cell) {δ δ' : ℝ}
    (hδ : 0 < δ) (hδδ' : 2 * δ ≤ δ') (u : ColumnSpace' S n) :
    twoHoleSmoothMask S n c R δ' (twoHoleSmoothMask S n c R δ u) =
      twoHoleSmoothMask S n c R δ' u := by
  refine Lp.ext ?_
  filter_upwards [twoHoleSmoothMask_coe S n c R δ' (twoHoleSmoothMask S n c R δ u),
    twoHoleSmoothMask_coe S n c R δ u, twoHoleSmoothMask_coe S n c R δ' u] with p h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul, twoHoleSmooth_mul_of_two_le hδ hδδ']

/-- For `0 < δ` and `2 δ ≤ δ'`, the mask at `δ'` absorbs the mask at `δ` applied after it. -/
theorem twoHoleSmoothMask_comp_of_two_le' (S : Lattice) (n : ℕ) (c R : Cell) {δ δ' : ℝ}
    (hδ : 0 < δ) (hδδ' : 2 * δ ≤ δ') (u : ColumnSpace' S n) :
    twoHoleSmoothMask S n c R δ (twoHoleSmoothMask S n c R δ' u) =
      twoHoleSmoothMask S n c R δ' u := by
  refine Lp.ext ?_
  filter_upwards [twoHoleSmoothMask_coe S n c R δ (twoHoleSmoothMask S n c R δ' u),
    twoHoleSmoothMask_coe S n c R δ' u] with p h1 h2
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (twoHoleSmooth c R δ n p),
    twoHoleSmooth_mul_of_two_le hδ hδδ']

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The reduced scales of two physical scales keep their order and positivity. -/
private theorem reduced_scales {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : 2 * δ ≤ δ') (hl : 1 ≤ l) :
    0 < δ / (l : ℝ) ∧ 2 * (δ / (l : ℝ)) ≤ δ' / (l : ℝ) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨div_pos hδ hl0, ?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hδδ' hl0.le

/-- For physical scales `0 < δ` and `2 δ ≤ δ'`, the physical mask at `δ'` absorbs the mask at `δ`
applied first. -/
theorem twoHolePhysicalSmoothMask_comp_of_two_le (E : GroundCell M l hl) (c R : Phys)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : 2 * δ ≤ δ')
    (u : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :
    E.twoHolePhysicalSmoothMask c R δ' (E.twoHolePhysicalSmoothMask c R δ u) =
      E.twoHolePhysicalSmoothMask c R δ' u := by
  obtain ⟨h1, h2⟩ := reduced_scales (l := l) hδ hδδ' hl
  exact twoHoleSmoothMask_comp_of_two_le _ _ _ _ h1 h2 u

/-- For physical scales `0 < δ` and `2 δ ≤ δ'`, the physical mask at `δ'` absorbs the mask at `δ`
applied after it. -/
theorem twoHolePhysicalSmoothMask_comp_of_two_le' (E : GroundCell M l hl) (c R : Phys)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : 2 * δ ≤ δ')
    (u : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :
    E.twoHolePhysicalSmoothMask c R δ (E.twoHolePhysicalSmoothMask c R δ' u) =
      E.twoHolePhysicalSmoothMask c R δ' u := by
  obtain ⟨h1, h2⟩ := reduced_scales (l := l) hδ hδδ' hl
  exact twoHoleSmoothMask_comp_of_two_le' _ _ _ _ h1 h2 u

/-- **Mask identity.** `J₀ ∘ J_δ = J₀` for the `8 δ` mask `J₀` and the `δ` mask `J_δ`. -/
theorem twoHolePhysicalSmoothMask_eight_comp (E : GroundCell M l hl) (c R : Phys) {δ : ℝ}
    (hδ : 0 < δ) (u : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :
    E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHolePhysicalSmoothMask c R δ u) =
      E.twoHolePhysicalSmoothMask c R (8 * δ) u :=
  E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ (by linarith) u

end GroundCell

end ThermalCrystals.Ground
