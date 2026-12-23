module

public import ThermalCrystals.Ground.SecondNucleusSelection

/-! # A column with one more electron held near the second nucleus

Let `z` be a column whose norm is symmetric in the spectators. Hold one spectator at `R + y`, behind
the two-hole mask. The square integral over a small ball of `y` is at most `‖z‖²`, without a factor
of the number of spectators, because the mask keeps all other spectators out of the ball. -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- The square integral over `y` of the masked column with one spectator held at `R + y` is at most
the squared norm of the column. -/
theorem lintegral_selection_le (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) {δ ρ₁ : ℝ}
    (hδ : 0 < δ) (hfit : ‖toCoordCLM S‖ * ρ₁ < 1 / 2)
    (hcell : ‖toCoordCLM S‖ * ρ₁ < δ / (l : ℝ))
    (z : ColumnSpace S (spectators M l))
    (hsym : ∀ π : Equiv.Perm (Fin (spectators M l)),
      ∀ᵐ p ∂columnMeasure S (spectators M l), ‖z (spectatorPermIndex π p)‖ = ‖z p‖) :
    ∫⁻ y in ball (0 : Phys) ρ₁,
      ‖selectionMap S (spectators_eq_succ hN) (E.twoHoleSmoothMask c R δ)
        z (Interacting.reducePosition S (R + y))‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 := by
  let hn' := spectators_eq_succ (Λ := Λ) (M := M) (l := l) hN
  let t := δ / (l : ℝ)
  let J₀ := E.twoHoleSmoothMask c R δ
  let w := selectionMap S hn' J₀ z
  have ht : 0 < t := div_pos hδ (by exact_mod_cast (show 0 < l by omega))
  -- Change of variables into the cell ball of radius `t`.
  have hF : Measurable fun θ => ‖w θ‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable w).eNorm.pow_const 2
  have hBD : ball (0 : Phys) ρ₁ ⊆ chartDisp S R := ball_subset_chartDisp S R hfit
  have hmapsto : ∀ y ∈ ball (0 : Phys) ρ₁, Interacting.reducePosition S (R + y) ∈ ball (Interacting.reducePosition S R) t := by
    intro y hy
    rw [mem_ball]
    calc dist (Interacting.reducePosition S (R + y)) (Interacting.reducePosition S R) ≤ ‖toCoordCLM S‖ * dist (R + y) R :=
          dist_reducePosition_le S _ _
      _ = ‖toCoordCLM S‖ * ‖y‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ ‖toCoordCLM S‖ * ρ₁ :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hy).le (norm_nonneg _)
      _ < t := hcell
  have hB : ∫⁻ y in ball (0 : Phys) ρ₁, ‖w (Interacting.reducePosition S (R + y))‖ₑ ^ 2 ≤
      ∫⁻ θ in ball (Interacting.reducePosition S R) t, ‖w θ‖ₑ ^ 2 ∂cellMeasure S := by
    have hres : (volume : Measure Phys).restrict (ball 0 ρ₁) =
        ((volume : Measure Phys).restrict (chartDisp S R)).restrict (ball 0 ρ₁) := by
      rw [Measure.restrict_restrict measurableSet_ball, inter_eq_self_of_subset_left hBD]
    rw [hres, ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← (measurePreserving_chartDisp S R).lintegral_comp (hF.indicator measurableSet_ball)]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ ball (0 : Phys) ρ₁
    · rw [indicator_of_mem hy, indicator_of_mem (hmapsto y hy)]
    · rw [indicator_of_notMem hy]; exact bot_le
  -- Masked single selection.
  have hC : ∫⁻ θ in ball (Interacting.reducePosition S R) t, ‖w θ‖ₑ ^ 2 ∂cellMeasure S ≤ ‖z‖ₑ ^ 2 := by
    refine le_of_eq_of_le (setLIntegral_congr_fun_ae measurableSet_ball ?_)
      (single_selection hn' z hsym (Interacting.reducePosition S c) (Interacting.reducePosition S R) ht)
    filter_upwards [selectionMap_coe S hn' J₀ z] with θ hθ _
    rw [hθ]
    rfl
  exact hB.trans hC

theorem integrableOn_selection (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) {ζ δ b : ℝ}
    (hζ : 0 ≤ ζ) (hfit : ‖toCoordCLM S‖ * b < 1 / 2) (D : ColumnSpace S (spectators M l)) :
    IntegrableOn (fun y : Phys => Real.exp (ζ * ‖y‖) •
      selectionMap S (spectators_eq_succ hN) (E.twoHoleSmoothMask c R δ)
        D (Interacting.reducePosition S (R + y))) (ball 0 b) := by
  let w := selectionMap S (spectators_eq_succ hN) (E.twoHoleSmoothMask c R δ) D
  have hmem : MemLp (fun y => w (Interacting.reducePosition S (R + y))) 2
      (volume.restrict (ball (0 : Phys) b)) :=
    ((Lp.memLp w).comp_measurePreserving (measurePreserving_chartDisp S R)).mono_measure
      (Measure.restrict_mono (ball_subset_chartDisp S R hfit) le_rfl)
  have : IsFiniteMeasure ((volume : Measure Phys).restrict (ball 0 b)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine (hmem.integrable one_le_two).bdd_smul (φ := fun y : Phys => Real.exp (ζ * ‖y‖))
    (Real.exp (ζ * b)) (Real.continuous_exp.comp
      (continuous_const.mul continuous_norm)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hζ)

/-- The masked column with one spectator held at `R + y`, times `e^(ζ ‖y‖)`, is integrable and
square integrable over a small ball of `y`, and its square integral is at most a constant times
`‖D‖²`. -/
theorem selection_bound (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) {ζ δ b : ℝ}
    (hζ : 0 ≤ ζ) (hδ : 0 < δ) (hfit : ‖toCoordCLM S‖ * b < 1 / 2)
    (hcell : ‖toCoordCLM S‖ * b < δ / (l : ℝ)) (D : ColumnSpace S (spectators M l))
    (hsym : ∀ π : Equiv.Perm (Fin (spectators M l)),
      ∀ᵐ p ∂columnMeasure S (spectators M l), ‖D (spectatorPermIndex π p)‖ = ‖D p‖) :
    let W := fun y : Phys => Real.exp (ζ * ‖y‖) •
      selectionMap S (spectators_eq_succ hN) (E.twoHoleSmoothMask c R δ)
        D (Interacting.reducePosition S (R + y))
    IntegrableOn W (ball 0 b) ∧ IntegrableOn (fun y => ‖W y‖ ^ 2) (ball 0 b) ∧
      (∫ y in ball (0 : Phys) b, ‖W y‖ ^ 2) ≤ Real.exp (ζ*b) ^ 2 * ‖D‖ ^ 2 := by
  intro W
  let w := selectionMap S (spectators_eq_succ hN) (E.twoHoleSmoothMask c R δ) D
  let u := fun y : Phys => w (Interacting.reducePosition S (R + y))
  have hmem : MemLp u 2 (volume.restrict (ball (0 : Phys) b)) :=
    ((Lp.memLp w).comp_measurePreserving (measurePreserving_chartDisp S R)).mono_measure
      (Measure.restrict_mono (ball_subset_chartDisp S R hfit) le_rfl)
  have hs := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hu : (∫ y in ball (0 : Phys) b, ‖u y‖ ^ 2) ≤ ‖D‖ ^ 2 := by
    have hraw : (∫⁻ y in ball (0 : Phys) b, ‖u y‖ₑ ^ 2) ≤ ‖D‖ₑ ^ 2 :=
      E.lintegral_selection_le hN c R hδ hfit hcell D hsym
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hraw
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at ht
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hs.1]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact ht
  have hi : IntegrableOn W (ball 0 b) := E.integrableOn_selection hN c R hζ hfit D
  have hbound : ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 b),
      ‖W y‖ ^ 2 ≤ Real.exp (ζ*b) ^ 2 * ‖u y‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    change ‖Real.exp (ζ * ‖y‖) • u y‖ ^ 2 ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hζ)) 2)
      (sq_nonneg _)
  have hm := hs.const_mul (Real.exp (ζ*b) ^ 2)
  have hi2 : IntegrableOn (fun y => ‖W y‖ ^ 2) (ball 0 b) := by
    refine hm.mono' (hi.1.norm.pow 2) ?_
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hy
  refine ⟨hi, hi2, (integral_mono_ae hi2 hm hbound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

end ThermalCrystals.Ground.GroundCell
