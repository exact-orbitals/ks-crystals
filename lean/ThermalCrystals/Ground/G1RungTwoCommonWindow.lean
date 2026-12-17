import ThermalCrystals.Ground.G1RungTwoDyadicCost
import ThermalCrystals.Ground.G1RungTwoWindowEnvelope

/-! # One quantitative receiver envelope from the finite cut slots -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The cost is a squared norm. The geometric series uses the gap between
the paid exponent and the exported exponent. -/
def g1CommonWindowSq (L ε₀ ε A : ℝ) : ℝ :=
  (2 * Real.exp (2 * ε * Real.log 2)) *
    (A * Real.exp (2 * (ε - ε₀) * L) / (1 - Real.exp (-2 * (ε - ε₀) * Real.log 2)))

private theorem g1_mesh_sum_nonneg {L ε₀ ε A : ℝ} (hgap : ε₀ < ε) (hA : 0 ≤ A) :
    0 ≤ A * Real.exp (2 * (ε - ε₀) * L) / (1 - Real.exp (-2 * (ε - ε₀) * Real.log 2)) := by
  have hd : 0 < ε - ε₀ := sub_pos.mpr hgap
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : -2 * (ε - ε₀) * Real.log 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hd) hlog
  exact div_nonneg (mul_nonneg hA (Real.exp_nonneg _))
    (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr hneg).le)

theorem g1CommonWindowSq_nonneg {L ε₀ ε A : ℝ} (hgap : ε₀ < ε) (hA : 0 ≤ A) :
    0 ≤ g1CommonWindowSq L ε₀ ε A :=
  mul_nonneg (by positivity) (g1_mesh_sum_nonneg hgap hA)

/-- The cost on one mesh interval is the sum of the actual slot integrals.
No pointwise comparison of different receiver representatives is required. -/
theorem g1_common_window_of_slot_mass {I : Type} [Fintype I]
    (L ε₀ ε : ℝ) (hgap : ε₀ < ε) (hε : 0 ≤ ε)
    (A : I → ℝ) (hA : ∀ i, 0 ≤ A i) (f : I → ℝ × Phys → ℝ≥0∞)
    (hm : ∀ i, Measurable (f i))
    (hslot : ∀ n i, (∫⁻ y, ∫⁻ x in g1HalfWindow L n, f i (x,y)) ≤
      ENNReal.ofReal (A i * Real.exp (-2 * ε₀ * g1HalfWindowTop L n))) :
    ∃ B : Phys → ℝ, Measurable B ∧ (∀ y, 0 ≤ B y) ∧ Integrable (fun y => B y ^ 2) ∧
      (∫ y, B y ^ 2) ≤ g1CommonWindowSq L ε₀ ε (∑ i, A i) ∧
      ∀ᵐ y : Phys, ∀ i x, x ≤ L →
        (∫⁻ t in Icc (x - Real.log 2) x, f i (t,y)) ≤
          ENNReal.ofReal ((B y * Real.exp (-ε * x)) ^ 2) := by
  classical
  let row (n : ℕ) (i : I) (y : Phys) := ∫⁻ x in g1HalfWindow L n, f i (x,y)
  let raw (n : ℕ) (y : Phys) := ∑ i, row n i y
  have hrow (n : ℕ) (i : I) : Measurable (row n i) := (hm i).lintegral_prod_left'
  have hraw (n : ℕ) : Measurable (raw n) :=
    Finset.measurable_fun_sum _ fun i _ => hrow n i
  have hsum : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  have mass (n : ℕ) : (∫⁻ y, raw n y) ≤
      ENNReal.ofReal ((∑ i, A i) * Real.exp (-2 * ε₀ * g1HalfWindowTop L n)) := by
    unfold raw
    rw [lintegral_finsetSum Finset.univ (f := row n) (fun i _ => hrow n i),Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hA i) (Real.exp_nonneg _))]
    exact Finset.sum_le_sum fun i _ => hslot n i
  let weight (n : ℕ) := ENNReal.ofReal (Real.exp (2 * ε * g1HalfWindowTop L n))
  let cost (n : ℕ) (y : Phys) := weight n * raw n y
  have hc (n : ℕ) : Measurable (cost n) := measurable_const.mul (hraw n)
  have total := g1_rungTwo_dyadic_cost_holds L ε₀ ε _ hgap hsum raw mass
  refine g1_rungTwo_window_envelope_holds L ε _ hε (g1_mesh_sum_nonneg hgap hsum)
    (fun i x y => f i (x,y)) cost hc total ?_
  refine .of_forall fun y n i => ?_
  have cancel : ENNReal.ofReal (Real.exp (-2 * ε * g1HalfWindowTop L n)) * weight n = 1 := by
    unfold weight
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    simp [neg_mul]
  unfold cost
  rw [← mul_assoc,cancel,one_mul]
  exact Finset.single_le_sum (f := fun j => row n j y) (fun _ _ => bot_le) (Finset.mem_univ i)

end ThermalCrystals.Ground
