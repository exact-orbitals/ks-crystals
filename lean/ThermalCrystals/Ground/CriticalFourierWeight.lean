module

public import ThermalCrystals.Ground.EvenFourierKernel
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The weight of the Sobolev space of order `n/2 + 2` on `ℝ^(n+1)`

The weight `(1 + ‖ξ‖²)^(-s/2)` with `s = (n+1)/2 + 3/2` is square integrable on `ℝ^(n+1)`. For an
even function the difference of the values at `X` and at the origin contains the factor
`cos(2π ξ·X) - 1`, which is of second order in `X`. The square of its product with the weight is
at most a constant times `kernelSq n ‖X‖ ξ`.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set
open scoped Topology FourierTransform
namespace ThermalCrystals.Ground.EvenFourier

/-- The order `s = n/2 + 2`, which is `3/2` more than half the dimension `n + 1`. -/
def order (n : ℕ) : ℝ := (n+4:ℝ)/2

/-- The weight `(1 + ‖ξ‖²)^(-s/2)` for the order `s` of `order n`. -/
def weight (n : ℕ) (ξ : Space n) : ℝ := (1+‖ξ‖^2)^(-(order n)/2)

theorem weight_nonneg (n : ℕ) (ξ : Space n) : 0≤weight n ξ := Real.rpow_nonneg (by positivity) _

theorem weight_le_one (n : ℕ) (ξ : Space n) : weight n ξ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by dsimp [order]; linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The weight is square integrable. -/
theorem weight_memLp (n : ℕ) : MemLp (weight n) 2 volume := by
  have hm : AEStronglyMeasurable (weight n) volume := (measurable_const.add (measurable_norm.pow_const (2:ℕ)) |>.pow_const (-(order n)/2)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have hi : Integrable (fun ξ : Space n => (1+‖ξ‖^2)^(-(n+4:ℝ)/2)) volume := integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := (volume : Measure (Space n))) (r := (n+4:ℝ))
    (by simp only [Space,finrank_euclideanSpace_fin,Nat.cast_add,Nat.cast_one];linarith)
  apply hi.congr
  filter_upwards with ξ
  unfold weight order
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+‖ξ‖^2)]
  congr 1
  ring

private theorem weight_sq_le (n : ℕ) {ξ : Space n} (hξ : 0<‖ξ‖) :
    (weight n ξ)^2≤(‖ξ‖^(n+4))⁻¹ := by
  have h₁ : 0≤1+‖ξ‖^2 := by positivity
  have hpow := Real.rpow_le_rpow_of_nonpos (show 0<‖ξ‖^2 by positivity)
    (show ‖ξ‖^2≤1+‖ξ‖^2 by linarith) (show -(order n)≤0 by dsimp [order];linarith [Nat.cast_nonneg (α := ℝ) n])
  calc (weight n ξ)^2 = (1+‖ξ‖^2)^(-(order n)) := by
         rw [weight,← Real.rpow_mul_natCast h₁];congr 1;push_cast;ring
       _ ≤ (‖ξ‖^2)^(-(order n)) := hpow
       _ = (‖ξ‖^(n+4))⁻¹ := by
         rw [Real.rpow_neg (sq_nonneg _),←Real.rpow_natCast ‖ξ‖ 2,←Real.rpow_mul hξ.le]
         congr 1
         rw [←Real.rpow_natCast ‖ξ‖ (n+4)]
         congr 1
         dsimp only [order];push_cast;ring

/-- The factor `cos(2π ξ·X) - 1`, which has no linear term in `X`. -/
def phase {n : ℕ} (X ξ : Space n) : ℝ := Real.cos (2*Real.pi*inner ℝ ξ X)-1

theorem phase_quadratic {n : ℕ} (X ξ : Space n) : |phase X ξ| ≤ (2*Real.pi^2)*(‖X‖*‖ξ‖)^2 := by
  let t := Real.pi*inner ℝ ξ X
  have eq : 2*Real.pi*inner ℝ ξ X=2*t := by dsimp [t];ring
  change |Real.cos (2*Real.pi*inner ℝ ξ X)-1|≤_
  rw [eq,Real.cos_two_mul_eq_one_sub,sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
  have hb : |inner ℝ ξ X|≤‖X‖*‖ξ‖ := (abs_real_inner_le_norm ξ X).trans_eq (mul_comm ..)
  have hb' : (inner ℝ ξ X)^2 ≤ (‖X‖*‖ξ‖)^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤‖X‖*‖ξ‖)).2 hb
  calc 2*Real.sin t^2 ≤ 2*t^2 := by linarith [Real.sin_sq_le_sq (x := t)]
       _ ≤ _ := by dsimp only [t];nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg Real.pi)]

/-- The constant `max(2π², 2)` in the bound of the factor `phase`. -/
def phaseConstant : ℝ := max (2*Real.pi^2) 2

theorem phaseConstant_pos : 0<phaseConstant := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_right ..)

/-- The factor `phase` is at most a constant times `min((‖X‖‖ξ‖)², 1)`. -/
theorem phase_bound {n : ℕ} (X ξ : Space n) :
    |phase X ξ| ≤ phaseConstant*min ((‖X‖*‖ξ‖)^2) 1 := by
  rw [mul_min_of_nonneg _ _ phaseConstant_pos.le]
  apply le_min
  · exact (phase_quadratic X ξ).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  · rw [mul_one]
    apply le_trans _ (le_max_right ..)
    unfold phase
    exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (2*Real.pi*inner ℝ ξ X)],by linarith [Real.cos_le_one (2*Real.pi*inner ℝ ξ X)]⟩

/-- The square of `phase X ξ * weight n ξ` is at most a constant times the kernel
`kernelSq n ‖X‖ ξ`. -/
theorem phase_weight_sq {n : ℕ} (X ξ : Space n) :
    (phase X ξ*weight n ξ)^2 ≤ phaseConstant^2*kernelSq n ‖X‖ ξ := by
  by_cases hξ : ξ=0
  · simp [hξ,phase,kernelSq]
  have hp : 0<‖ξ‖ := norm_pos_iff.mpr hξ
  let z := (‖X‖*‖ξ‖)^2
  have hz : 0≤z := sq_nonneg _
  have b := phase_bound X ξ
  have bs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg phaseConstant_pos.le (le_min hz zero_le_one))).2 b
  rw [sq_abs] at bs
  have mm : (min z 1)^2 = min ((‖X‖*‖ξ‖)^4) 1 := by
    by_cases q : z≤1
    · rw [min_eq_left q,min_eq_left]
      · dsimp [z];ring
      · simpa only [z,←pow_mul] using pow_le_one₀ hz q (n := 2)
    · rw [min_eq_right (le_of_not_ge q),one_pow,min_eq_right]
      simpa only [z,←pow_mul] using one_le_pow₀ (le_of_not_ge q) (n := 2)
  rw [mul_pow] at bs ⊢
  change (phase X ξ)^2 ≤ phaseConstant^2*(min z 1)^2 at bs
  calc (phase X ξ)^2*(weight n ξ)^2 ≤ (phaseConstant^2*(min z 1)^2)*(‖ξ‖^(n+4))⁻¹ :=
         mul_le_mul bs (weight_sq_le n hp) (sq_nonneg _) (by positivity)
       _ = _ := by rw [mm];unfold kernelSq;ring

end ThermalCrystals.Ground.EvenFourier
