module

public import ThermalCrystals.Ground.TwoHoleCountWindows
public import ThermalCrystals.Ground.TwoTagChartCount
public import Mathlib.Analysis.MeanInequalitiesPow
public import ThermalCrystals.Ground.CountMoment

/-! # Ground moments of the smooth two-hole count

The total mass of the physical window coefficients is finite. Weighted Jensen and
Tonelli therefore turn the fixed-chart count theorem into a bound on the full
smooth spectator multiplier on the two-tag column.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace ThermalCrystals.Ground

open Interacting

/-- The grid indices for windows about either center. -/
abbrev TwoWindowIndex := FourierMode ⊕ FourierMode

/-- The sum of the window weights. -/
def windowMass (h : ℝ) : TwoWindowIndex → ℝ := Sum.elim (twoHoleCountWindowWeight h) (twoHoleCountWindowWeight h)

theorem windowMass_nonneg (h : ℝ) (i : TwoWindowIndex) : 0 ≤ windowMass h i := by
  cases i <;> apply twoHoleCountWindowWeight_nonneg

theorem windowMass_summable (h : ℝ) : Summable (windowMass h) :=
  Summable.sum _ (summable_twoHoleCountWindowWeight h) (summable_twoHoleCountWindowWeight h)

private theorem one_le_weight_sum (h : ℝ) : 1 ≤ ∑' i, windowMass h i := by
  have hb := (windowMass_summable h).le_tsum (Sum.inl 0) fun j _ => windowMass_nonneg h j
  refine le_trans ?_ hb
  change 1 ≤ twoHoleCountWindowWeight h 0
  simp [twoHoleCountWindowWeight]
  exact one_le_pow₀ (by nlinarith [inv_nonneg.mpr (sq_nonneg h)])

/-- The count window indexed by a center and a mesh point. -/
private def window (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (h : ℝ) (c R : Phys) : TwoWindowIndex → Set Cell :=
  Sum.elim (twoHoleCountWindow Λ l hl h c) (twoHoleCountWindow Λ l hl h R)

theorem weight_mul_summable {ι : Type*} {w a : ι → ℝ} (hw : Summable w)
    (h0 : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) {K : ℝ} (hK : ∀ j, a j ≤ K) :
    Summable fun j => w j * a j :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (h0 j) (ha j))
    (fun j => mul_le_mul_of_nonneg_left (hK j) (h0 j)) (hw.mul_right K)

private theorem shifted_window_bound (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {h : ℝ} (hh : 0 < h)
    (c R : Phys) {n : ℕ} (p : TwoColumnIndex n) :
    twoHoleCountMajorant l (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R)
        (fun i => (p.2.2.2 i).1) ≤
      ∑' j, windowMass h j * (1 + twoSpecCount (window Λ l hl h c R j) p) := by
  let U := window Λ l hl h c R
  have sm (u : FourierMode → Set Cell) : Summable (fun j => twoHoleCountWindowWeight h j * twoSpecCount (u j) p) :=
    weight_mul_summable (summable_twoHoleCountWindowWeight h) (twoHoleCountWindowWeight_nonneg h)
      (fun _ => twoSpecCount_nonneg _ p) (fun _ => twoSpecCount_le _ p)
  have st : Summable (fun j => windowMass h j * twoSpecCount (U j) p) :=
    Summable.sum _ (sm _) (sm _)
  calc
    _ ≤ 1 + ((∑' j, twoHoleCountWindowWeight h j * twoSpecCount (twoHoleCountWindow Λ l hl h c j) p) +
        ∑' j, twoHoleCountWindowWeight h j * twoSpecCount (twoHoleCountWindow Λ l hl h R j) p) :=
      twoHoleCountMajorant_le_windows Λ l hl hh c R p
    _ ≤ (∑' j, windowMass h j) + ∑' j, windowMass h j * twoSpecCount (U j) p := by
      rw [Summable.tsum_sum (f := fun j => windowMass h j * twoSpecCount (U j) p) (sm _) (sm _)]
      exact add_le_add (one_le_weight_sum h) le_rfl
    _ = _ := by rw [← (windowMass_summable h).tsum_add st]; apply tsum_congr; intro j; ring

/-- A single summable family of shifted local counts dominates the smooth multiplier.
The two copies of the grid are centred at the two holes. -/
theorem twoHoleCountMajorant_le_shiftedWindows (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l)
    {h : ℝ} (hh : 0 < h) (c R : Phys) {n : ℕ} (p : TwoColumnIndex n) :
    twoHoleCountMajorant l (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (fun i => (p.2.2.2 i).1) ≤
      ∑' j : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ),
        Sum.elim (twoHoleCountWindowWeight h) (twoHoleCountWindowWeight h) j *
          (1 + twoSpecCount (Sum.elim (twoHoleCountWindow Λ l hl h c)
            (twoHoleCountWindow Λ l hl h R) j) p) :=
  shifted_window_bound Λ l hl hh c R p

/-- Discrete Jensen for a finite-mass weight and bounded nonnegative observations. -/
theorem window_jensen {ι : Type*} {w a : ι → ℝ} (hw : Summable w) (hw0 : ∀ j, 0 ≤ w j)
    (ha : ∀ j, 0 ≤ a j) {K : ℝ} (hK : ∀ j, a j ≤ K) (m : ℕ) :
    (∑' j, w j * a j)^(m+1) ≤ (∑' j, w j)^m * ∑' j, w j * a j^(m+1) := by
  classical
  let Y := fun j => w j * a j^(m+1)
  have hX := weight_mul_summable hw hw0 ha hK
  have hY : Summable Y := weight_mul_summable hw hw0 (fun j => pow_nonneg (ha j) _)
    (fun j => pow_le_pow_left₀ (ha j) (hK j) (m+1))
  have hs (s : Finset ι) : (∑ j ∈ s, w j * a j)^(m+1) ≤
      (∑ j ∈ s, w j)^m * ∑ j ∈ s, Y j := by
    let T := ∑ j ∈ s, w j
    have h0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hw0 j)
    by_cases ht : T = 0
    · have hnull := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ s) => hw0 j)).mp ht
      rw [show ∑ j ∈ s, w j * a j = 0 from Finset.sum_eq_zero fun j hj => by rw [hnull j hj, zero_mul]]
      simp only [zero_pow (Nat.succ_ne_zero m)]
      exact mul_nonneg (pow_nonneg h0 _) (Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (pow_nonneg (ha j) _))
    · have hp : 0 < T := lt_of_le_of_ne h0 (Ne.symm ht)
      have hun : ∑ j ∈ s, w j / T = 1 := by rw [← Finset.sum_div]; exact div_self ht
      have hb := Real.pow_arith_mean_le_arith_mean_pow s (fun j => w j / T) a
        (fun j _ => div_nonneg (hw0 j) h0) hun (fun j _ => ha j) (m+1)
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div] at hb
      rw [div_pow, div_le_div_iff₀ (pow_pos hp _) hp] at hb
      change _ ≤ T^m * _
      rw [pow_succ T m] at hb
      apply le_of_mul_le_mul_right _ hp
      simpa [Y, mul_assoc, mul_left_comm, mul_comm] using hb
  exact le_of_tendsto_of_tendsto' (hX.hasSum.pow _) ((hw.hasSum.pow _).mul hY.hasSum) hs

/-- The spectator count of a window in the two-tag column. -/
def columnCount (l : ℕ) (c R : Cell) {n : ℕ} (p : TwoColumnIndex n) : ℝ :=
  twoHoleCountMajorant l c R (fun i => (p.2.2.2 i).1)

private theorem columnCount_measurable (l : ℕ) (c R : Cell) (n : ℕ) :
    Measurable (columnCount (n := n) l c R) := by
  have e (i : Fin n) : Measurable (fun p : TwoColumnIndex n => (p.2.2.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (Finset.measurable_fun_sum Finset.univ fun i _ =>
    ((continuous_twoHoleCountKernel l c).measurable.comp (e i)).add
      ((continuous_twoHoleCountKernel l R).measurable.comp (e i))).const_add 1

private theorem columnCount_le (l : ℕ) (c R : Cell) {n : ℕ} (p : TwoColumnIndex n) :
    columnCount l c R p ≤ 1 + 2 * (n:ℝ) := by
  unfold columnCount twoHoleCountMajorant
  have H := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    add_le_add (twoHoleCountKernel_le_one l c (p.2.2.2 i).1) (twoHoleCountKernel_le_one l R (p.2.2.2 i).1)
  simpa [two_mul] using add_le_add_left H 1

/-- Multiplication by a power of the smooth count on the two-tag column. -/
def twoHoleCountMajorantMul (S : Lattice) (l : ℕ) (c R : Cell) (n b : ℕ) :
    ColumnSpace' S n →L[ℂ] ColumnSpace' S n :=
  spectatorMul' S n (fun p => columnCount l c R p ^ b)

private theorem enorm_sq_mul {S : Lattice} {n : ℕ} (f : TwoColumnIndex n → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ p, |f p| ≤ B) (u : ColumnSpace' S n) :
    ‖spectatorMul' S n f u‖ₑ^2 =
      ∫⁻ p, ENNReal.ofReal (f p ^ 2) * ‖u p‖ₑ^2 ∂twoTagColumnMeasure S n := by
  let v := spectatorMul' S n f u
  have fin := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have h := norm_sq_toLp (Lp.memLp v)
  rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable v)] at h
  change ‖v‖ₑ^2 = _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h, ENNReal.ofReal_toReal fin.ne]
  apply lintegral_congr_ae
  filter_upwards [spectatorMul'_coe hf hB u] with p hp
  change v p = _ at hp
  rw [hp, eNorm_mul, mul_pow, ← ofReal_norm (f p : ℂ), Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem window_measurable (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (h : ℝ) (c R : Phys)
    (j : TwoWindowIndex) : MeasurableSet (window Λ l hl h c R j) := by
  cases j <;> apply measurableSet_twoHoleCountWindow

/-- Pointwise Hilbert-space comparison, with fixed-order moments on all the physical windows. -/
private theorem countMul_le_windows (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {h : ℝ} (hh : 0 < h)
    (c R : Phys) {n : ℕ} (b : ℕ) (u : ColumnSpace' (Λ.supercell l hl) n) :
    ‖twoHoleCountMajorantMul (Λ.supercell l hl) l (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) n b u‖ₑ^2 ≤
    ENNReal.ofReal ((∑' j, windowMass h j)^(2*b+1)) *
      ∑' j, ENNReal.ofReal (windowMass h j) *
        ‖twoCountMul (Λ.supercell l hl) n (window Λ l hl h c R j) (b+1) u‖ₑ^2 := by
  let S := Λ.supercell l hl
  let Z := columnCount (n := n) l (greenProjection S c) (greenProjection S R)
  let U := window Λ l hl h c R
  let A (j : TwoWindowIndex) (p : TwoColumnIndex n) := 1 + twoSpecCount (U j) p
  let Y (j : TwoWindowIndex) (p : TwoColumnIndex n) := windowMass h j * A j p ^ (2*b+2)
  let K := (∑' j, windowMass h j)^(2*b+1)
  have hA (j p) : 0 ≤ A j p := by dsimp [A]; linarith [twoSpecCount_nonneg (U j) p]
  have hK : 0 ≤ K := pow_nonneg (tsum_nonneg (windowMass_nonneg h)) _
  have hU (j) := window_measurable Λ l hl h c R j
  have hZ (p) : 1 ≤ Z p := one_le_twoHoleCountMajorant ..
  have point (p : TwoColumnIndex n) : (Z p^b)^2 ≤ K * ∑' j, Y j p := by
    rw [← pow_mul, mul_comm b 2]
    have H := window_jensen (windowMass_summable h) (windowMass_nonneg h) (fun j => hA j p)
      (fun j => add_le_add (le_refl (1:ℝ)) (twoSpecCount_le (U j) p)) (2*b+1)
    exact (pow_le_pow_right₀ (hZ p) (by omega : 2*b ≤ 2*b+2)).trans
      ((pow_le_pow_left₀ (zero_le_one.trans (hZ p)) (shifted_window_bound Λ l hl hh c R p) _).trans H)
  have hY (p) : Summable (fun j => Y j p) := weight_mul_summable (windowMass_summable h) (windowMass_nonneg h)
    (fun j => pow_nonneg (hA j p) _) (fun j => pow_le_pow_left₀ (hA j p)
      (add_le_add (le_refl (1:ℝ)) (twoSpecCount_le (U j) p)) _)
  have unit (j) : ‖twoCountMul S n (U j) (b+1) u‖ₑ^2 =
      ∫⁻ p, ENNReal.ofReal (A j p ^ (2*b+2)) * ‖u p‖ₑ^2 ∂twoTagColumnMeasure S n := by
    rw [twoCountMul, enorm_sq_mul _ (measurable_twoCountWeight (hU j) _) (abs_twoCountWeight_le _ _)]
    apply lintegral_congr
    intro p
    change ENNReal.ofReal ((A j p ^ (b+1))^2) * _ = _
    rw [← pow_mul, show (b+1)*2 = 2*b+2 by omega]
  let D (j : TwoWindowIndex) (p : TwoColumnIndex n) := ENNReal.ofReal (Y j p) * ‖u p‖ₑ^2
  have mD (j) : AEMeasurable (D j) (twoTagColumnMeasure S n) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (((measurable_twoSpecCount (hU j)).const_add 1).pow_const _))).aemeasurable.mul
      ((Lp.aestronglyMeasurable u).aemeasurable.eNorm.pow_const 2)
  change ‖spectatorMul' S n (fun p => Z p^b) u‖ₑ^2 ≤ _
  rw [enorm_sq_mul _ ((columnCount_measurable l _ _ n).pow_const b) (B := (1+2*(n:ℝ))^b)
    (fun p => by rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans (hZ p)) b)]; exact pow_le_pow_left₀ (zero_le_one.trans (hZ p)) (columnCount_le ..) _)]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal K * ∑' j, D j p ∂twoTagColumnMeasure S n := by
      apply lintegral_mono
      intro p
      simp only [D]
      rw [ENNReal.tsum_mul_right, ← mul_assoc, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (windowMass_nonneg h j) (pow_nonneg (hA j p) _)) (hY p), ← ENNReal.ofReal_mul hK]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (point p)) _
    _ = ENNReal.ofReal K * ∑' j, ∫⁻ p, D j p ∂twoTagColumnMeasure S n := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum mD]
    _ = _ := by
      congr 1
      apply tsum_congr
      intro j
      rw [unit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro p
      dsimp only [D, Y]
      rw [ENNReal.ofReal_mul (windowMass_nonneg h j), mul_assoc]

/-- Every fixed power of the smooth spectator count, multiplied by the two-tag
ground column, has uniformly bounded squared norm on fixed tag charts. -/
theorem GroundCell.twoHoleCountMajorant_moment {Λ : Lattice} {M : NeutralMotif Λ}
    (r₁ r₂ : ℝ) (b : ℕ) :
    ∃ C : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
      (z₁ z₂ c R : Phys) {A B : Set Cell}, MeasurableSet A → MeasurableSet B →
      A ⊆ torusBall (Λ.supercell l hl) z₁ r₁ → B ⊆ torusBall (Λ.supercell l hl) z₂ r₂ →
      ∫⁻ xy in A ×ˢ B, ‖twoHoleCountMajorantMul (Λ.supercell l hl) l
          (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R)
          (M.q*l^3-2) b (Γ.twoColumn hN xy)‖ₑ^2
          ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) ≤ ENNReal.ofReal C := by
  let T := ∑' j, ThermalCrystals.Ground.windowMass 1 j
  let K := T^(2*b+1)
  have hT : 0 ≤ T := tsum_nonneg (windowMass_nonneg 1)
  have hK : 0 ≤ K := pow_nonneg hT _
  obtain ⟨C, bound⟩ := GroundCell.twoTag_count_moment (M := M) r₁ r₂ (twoHoleCountWindowRadius Λ 1) (b+1)
  refine ⟨K*(T*C), ?_⟩
  intro l hl Γ hN z₁ z₂ c R A B hA hB hsubA hsubB
  let S := Λ.supercell l hl
  let U := window Λ l hl 1 c R
  let F (j : TwoWindowIndex) (xy : Cell × Cell) := ‖twoCountMul S (M.q*l^3-2) (U j) (b+1) (Γ.twoColumn hN xy)‖ₑ^2
  let μ := ((cellMeasure S).prod (cellMeasure S)).restrict (A ×ˢ B)
  have mF (j) : Measurable (F j) :=
    ((twoCountMul S (M.q*l^3-2) (U j) (b+1)).continuous.comp_stronglyMeasurable (Γ.twoColumn_stronglyMeasurable hN)).eNorm.pow_const _
  have intF (j) : ∫⁻ xy, F j xy ∂μ ≤ ENNReal.ofReal C := by
    obtain ⟨z, inc⟩ : ∃ z, U j ⊆ torusBall S z (twoHoleCountWindowRadius Λ 1) := by
      cases j <;> exact ⟨_, Subset.rfl⟩
    exact bound Γ hN z₁ z₂ z hA hB (window_measurable Λ l hl 1 c R j) hsubA hsubB inc
  calc
    _ ≤ ∫⁻ xy, ENNReal.ofReal K * ∑' j, ENNReal.ofReal (ThermalCrystals.Ground.windowMass 1 j) * F j xy ∂μ :=
      lintegral_mono fun xy => countMul_le_windows Λ l hl (h := 1) (by norm_num) c R b (Γ.twoColumn hN xy)
    _ = ENNReal.ofReal K * ∑' j, ENNReal.ofReal (ThermalCrystals.Ground.windowMass 1 j) * ∫⁻ xy, F j xy ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum (fun j => ((mF j).const_mul _).aemeasurable)]
      congr 1
      exact tsum_congr fun j => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K * ∑' j, ENNReal.ofReal (ThermalCrystals.Ground.windowMass 1 j) * ENNReal.ofReal C :=
      mul_le_mul_right (tsum_le_tsum fun j => mul_le_mul_right (intF j) _) _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (windowMass_nonneg 1) (windowMass_summable 1),
        ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hT]

end ThermalCrystals.Ground
