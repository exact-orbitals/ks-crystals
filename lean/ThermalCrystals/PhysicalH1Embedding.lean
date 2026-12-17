import ThermalCrystals.H1Basics
import ThermalCrystals.LatticeSums

/-!
# Fourier H¹ embeds into L⁴ on the reduced cell

For the lattice-independent L⁴ estimate, square a Fourier polynomial, group the
pairs by their total frequency, and apply weighted Cauchy–Schwarz in each group.
The reciprocal square of the Fourier H¹ weight is summable in three dimensions.
The Fourier partial sums converge in L², so the uniform L⁴ bound passes to the
original function by lower semicontinuity under convergence in measure.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section

namespace ThermalCrystals

local notation "Modes" => Fin 3 → ℤ

local notation "weight" => (fun n : Modes => (1 : ℝ) + ∑ i, (n i : ℝ) ^ 2)

private theorem weight_pos (n : Modes) : 0 < weight n := by positivity

/-- The reciprocal square of the inhomogeneous Fourier H¹ weight on `ℤ³` is summable. -/
private theorem summable_inverse_weight_sq : Summable (fun n : Modes => (weight n)⁻¹ ^ 2) := by
  let b (k : ℤ) := (1 + (k : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)
  have hb : Summable b := summable_one_add_int_sq_rpow (a := 2 / 3) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (summable_prod_fin3_int hb (fun _ => Real.rpow_nonneg (by positivity) _))
  have hprod : (∏ i : Fin 3, (1 + (n i : ℝ) ^ 2)) ≤ weight n ^ 3 := by
    calc
      (∏ i : Fin 3, (1 + (n i : ℝ) ^ 2)) ≤ ∏ _i : Fin 3, weight n := by
        apply Finset.prod_le_prod₀ (fun i _ => by positivity)
        intro i hi
        exact add_le_add_right (Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) hi) 1
      _ = _ := by simp
  change (weight n)⁻¹ ^ 2 ≤ ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)
  rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  have heq : (weight n ^ 3) ^ (-(2 / 3) : ℝ) = (weight n)⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (weight_pos n).le, Nat.cast_ofNat,
      show (3 : ℝ) * (-(2 / 3) : ℝ) = -2 by norm_num,
      Real.rpow_neg (weight_pos n).le, Real.rpow_ofNat, inv_pow]
  rw [← heq]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hprod (by norm_num)

/-- A pair of modes with fixed sum is determined by either of its coordinates.
Thus the sum of products of reciprocal weights over the pair set is uniformly
bounded by the sum of reciprocal squared weights. -/
private theorem inverse_weights_on_fiber (S : Finset (Modes × Modes)) (k : Modes)
    (hS : ∀ p ∈ S, p.1 + p.2 = k) :
    (∑ p ∈ S, (weight p.1)⁻¹ * (weight p.2)⁻¹) ≤ ∑' n, (weight n)⁻¹ ^ 2 := by
  classical
  have h₁ : Set.InjOn Prod.fst (S : Set (Modes × Modes)) := by
    intro p hp q hq h
    exact Prod.ext h (add_left_cancel (show p.1 + p.2 = p.1 + q.2 by
      rw [hS p hp, h, hS q hq]))
  have h₂ : Set.InjOn Prod.snd (S : Set (Modes × Modes)) := by
    intro p hp q hq h
    exact Prod.ext (add_right_cancel (show p.1 + p.2 = q.1 + p.2 by
      rw [hS p hp, h, hS q hq])) h
  have hb₁ : (∑ p ∈ S, (weight p.1)⁻¹ ^ 2) ≤ ∑' n, (weight n)⁻¹ ^ 2 := by
    rw [← Finset.sum_image (f := fun n => (weight n)⁻¹ ^ 2) h₁]
    exact summable_inverse_weight_sq.sum_le_tsum _ (fun n _ => sq_nonneg _)
  have hb₂ : (∑ p ∈ S, (weight p.2)⁻¹ ^ 2) ≤ ∑' n, (weight n)⁻¹ ^ 2 := by
    rw [← Finset.sum_image (f := fun n => (weight n)⁻¹ ^ 2) h₂]
    exact summable_inverse_weight_sq.sum_le_tsum _ (fun n _ => sq_nonneg _)
  calc
    (∑ p ∈ S, (weight p.1)⁻¹ * (weight p.2)⁻¹) ≤
        ∑ p ∈ S, ((weight p.1)⁻¹ ^ 2 + (weight p.2)⁻¹ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro p _
      nlinarith [sq_nonneg ((weight p.1)⁻¹ - (weight p.2)⁻¹)]
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith

private theorem mode_pair_sum_bound (S : Finset (Modes × Modes)) (k : Modes)
    (hS : ∀ p ∈ S, p.1 + p.2 = k) (a : Modes → ℂ) :
    ‖∑ p ∈ S, a p.1 * a p.2‖ ^ 2 ≤
      (∑' n, (weight n)⁻¹ ^ 2) * (∑ p ∈ S, (weight p.1 * ‖a p.1‖ ^ 2) * (weight p.2 * ‖a p.2‖ ^ 2)) := by
  let w (p : Modes × Modes) := weight p.1 * weight p.2
  have hw (p : Modes × Modes) : 0 < w p := mul_pos (weight_pos _) (weight_pos _)
  let u (p : Modes × Modes) := Real.sqrt (w p) * (‖a p.1‖ * ‖a p.2‖)
  let v (p : Modes × Modes) := (Real.sqrt (w p))⁻¹
  have huv (p : Modes × Modes) : u p * v p = ‖a p.1 * a p.2‖ := by
    simp only [u, v, norm_mul]
    field_simp [(Real.sqrt_pos.mpr (hw p)).ne']
  have hu (p : Modes × Modes) : u p ^ 2 =
      (weight p.1 * ‖a p.1‖ ^ 2) * (weight p.2 * ‖a p.2‖ ^ 2) := by
    rw [show u p = _ from rfl, mul_pow, Real.sq_sqrt (hw p).le, mul_pow]
    dsimp only [w]
    ring
  have hv (p : Modes × Modes) : v p ^ 2 = (weight p.1)⁻¹ * (weight p.2)⁻¹ := by
    change (Real.sqrt (w p))⁻¹ ^ 2 = _
    rw [inv_pow, Real.sq_sqrt (hw p).le]
    simp only [w, mul_inv_rev, mul_comm]
  calc
    ‖∑ p ∈ S, a p.1 * a p.2‖ ^ 2 ≤ (∑ p ∈ S, ‖a p.1 * a p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ p ∈ S, u p ^ 2) * (∑ p ∈ S, v p ^ 2) := by
      simp_rw [← huv]
      exact Finset.sum_mul_sq_le_sq_mul_sq S u v
    _ ≤ (∑' n, (weight n)⁻¹ ^ 2) * (∑ p ∈ S, (weight p.1 * ‖a p.1‖ ^ 2) * (weight p.2 * ‖a p.2‖ ^ 2)) := by
      rw [mul_comm]
      simp_rw [hu, hv]
      exact mul_le_mul_of_nonneg_right (inverse_weights_on_fiber S k hS)
        (Finset.sum_nonneg fun _ _ => by positivity)

/-- The finite Fourier polynomial with coefficients `a` on the set of modes `S`. -/
def cellFourierPolynomial (S : Finset Modes) (a : Modes → ℂ) : C(Cell, ℂ) :=
  ∑ n ∈ S, a n • UnitAddTorus.mFourier n

private theorem coeff_sum_modes {ι : Type*} (S : Finset ι) (m : ι → Modes) (a : ι → ℂ) (k : Modes) :
    coeff (fun θ => ∑ i ∈ S, a i * UnitAddTorus.mFourier (m i) θ) k =
      ∑ i ∈ S with m i = k, a i := by
  classical
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  unfold coeff
  simp_rw [Finset.mul_sum, mul_left_comm (UnitAddTorus.mFourier (-k) _)]
  rw [integral_finsetSum S]
  · simp_rw [integral_const_mul]
    change (∑ i ∈ S, a i * coeff (fun θ => UnitAddTorus.mFourier (m i) θ) k) = _
    simp [coeff_mFourier, Finset.sum_filter, eq_comm]
  · intro i hi
    have hc : Continuous (fun θ : Cell =>
        a i * (UnitAddTorus.mFourier (-k) θ * UnitAddTorus.mFourier (m i) θ)) :=
      continuous_const.mul ((UnitAddTorus.mFourier (-k)).continuous.mul (UnitAddTorus.mFourier (m i)).continuous)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_fourierPolynomial_norm_pow_four (S : Finset Modes) (a : Modes → ℂ) :
    (∫ θ, ‖cellFourierPolynomial S a θ‖ ^ 4 ∂μcell) ≤
      (∑' n, (weight n)⁻¹ ^ 2) * (∑ n ∈ S, weight n * ‖a n‖ ^ 2) ^ 2 := by
  classical
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let P := cellFourierPolynomial S a
  let pairs := S ×ˢ S
  let freq (p : Modes × Modes) := p.1 + p.2
  let T := pairs.image freq
  let u (p : Modes × Modes) := (weight p.1 * ‖a p.1‖ ^ 2) * (weight p.2 * ‖a p.2‖ ^ 2)
  have hmem (p : Modes × Modes) (hp : p ∈ pairs) : freq p ∈ T := Finset.mem_image_of_mem freq hp
  have hsquare : (fun θ => P θ ^ 2) =
      fun θ => ∑ p ∈ pairs, (a p.1 * a p.2) * UnitAddTorus.mFourier (freq p) θ := by
    funext θ
    simp only [P, cellFourierPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, pow_two, pairs, Finset.sum_mul_sum, Finset.sum_product, freq,
      UnitAddTorus.mFourier_add]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
    ring
  have hcoeff (n : Modes) :
      coeff (fun θ => P θ ^ 2) n = ∑ p ∈ pairs with freq p = n, a p.1 * a p.2 := by
    rw [hsquare]
    exact coeff_sum_modes pairs freq (fun p => a p.1 * a p.2) n
  have hP2 : MemLp (fun θ : Cell => P θ ^ 2) 2 μcell := by
    rw [← (funext (ContinuousMap.pow_apply P 2) : ⇑(P ^ 2) = fun θ => P θ ^ 2)]
    exact ContinuousMap.memLp (p := 2) μcell ℂ (P ^ 2)
  have hparseval := parseval hP2
  have hnorm : (∫ θ, ‖P θ‖ ^ 4 ∂μcell) = ∑' n, ‖coeff (fun θ => P θ ^ 2) n‖ ^ 2 := by
    rw [hparseval.tsum_eq]
    simp only [norm_pow, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide]
  have hz (n : Modes) (hn : n ∉ T) : ‖coeff (fun θ => P θ ^ 2) n‖ ^ 2 = 0 := by
    have hnone : pairs.filter (fun p => freq p = n) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      intro p hp hp'
      exact hn (hp' ▸ hmem p hp)
    simp [hcoeff, hnone]
  change (∫ θ, ‖P θ‖ ^ 4 ∂μcell) ≤ _
  rw [hnorm, tsum_eq_sum hz]
  calc
    (∑ n ∈ T, ‖coeff (fun θ => P θ ^ 2) n‖ ^ 2) ≤
        ∑ n ∈ T, (∑' k, (weight k)⁻¹ ^ 2) * (∑ p ∈ pairs with freq p = n, u p) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [hcoeff]
      exact mode_pair_sum_bound _ n (fun p hp => (Finset.mem_filter.mp hp).2) a
    _ = (∑' n, (weight n)⁻¹ ^ 2) * (∑ n ∈ S, weight n * ‖a n‖ ^ 2) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmem u]
      simp only [pairs, Finset.sum_product, u, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem finite_polynomial_L4 (S : Finset Modes) (a : Modes → ℂ) :
    eLpNorm (cellFourierPolynomial S a) 4 μcell ≤ ENNReal.ofReal
      ((∑' n, (weight n)⁻¹ ^ 2) ^ (1 / 4 : ℝ) * Real.sqrt (∑ n ∈ S, weight n * ‖a n‖ ^ 2)) := by
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hmem := ContinuousMap.memLp (p := 4) μcell ℂ (cellFourierPolynomial S a)
  rw [← ofReal_lpNorm hmem]
  apply ENNReal.ofReal_le_ofReal
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hmem.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have hA : 0 ≤ ∑ n ∈ S, weight n * ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ ∑' n, (weight n)⁻¹ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  calc
    (∫ θ, ‖cellFourierPolynomial S a θ‖ ^ 4 ∂μcell) ^ (4 : ℝ)⁻¹ ≤
        ((∑' n, (weight n)⁻¹ ^ 2) * (∑ n ∈ S, weight n * ‖a n‖ ^ 2) ^ 2) ^ (4 : ℝ)⁻¹ :=
      Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
        (integral_fourierPolynomial_norm_pow_four S a) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow hB (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hA, Real.sqrt_eq_rpow]
      norm_num

theorem polynomial_tendstoInMeasure {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    TendstoInMeasure μcell (fun S : Finset Modes => (cellFourierPolynomial S (coeff f) : Cell → ℂ)) atTop f := by
  classical
  let Q (S : Finset Modes) : Lp ℂ 2 μcell :=
    ∑ n ∈ S, coeff f n • UnitAddTorus.mFourierLp 2 n
  have hQ : Tendsto Q atTop (𝓝 (cellToLp hf)) := by
    have hsum := (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr (cellToLp hf)
    unfold HasSum at hsum
    simp only [← coeff_eq_repr hf, UnitAddTorus.coe_mFourierBasis,
      SummationFilter.unconditional_filter] at hsum
    dsimp only [Q, μcell]
    exact hsum
  have hPQ (S : Finset Modes) : (Q S : Cell → ℂ) =ᵐ[μcell]
      (cellFourierPolynomial S (coeff f) : Cell → ℂ) := by
    refine (Lp.coeFn_finsetSum S _).trans ?_
    have heq (n : Modes) :
        ((coeff f n • UnitAddTorus.mFourierLp 2 n : Lp ℂ 2 μcell) : Cell → ℂ) =ᵐ[μcell]
          fun θ => coeff f n • UnitAddTorus.mFourier n θ := by
      refine (Lp.coeFn_smul _ _).trans ?_
      exact (UnitAddTorus.coeFn_mFourierLp 2 n).fun_comp (fun z : ℂ => coeff f n • z)
    have hsum := eventuallyEq_sum (s := S) (fun n _ => heq n)
    refine hsum.trans (Eventually.of_forall fun θ => ?_)
    simp only [Finset.sum_apply, cellFourierPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  exact (tendstoInMeasure_of_tendsto_Lp hQ).congr hPQ hf.coeFn_toLp

/-- The standard three-dimensional reduced cell has a uniform Fourier H¹ to L⁴ bound. -/
theorem fourier_h1_lpNorm_four :
    ∃ C > (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
      MemLp f 4 μcell ∧
        lpNorm f 4 μcell ≤ C * Real.sqrt (∑' n : Modes, (1 + ∑ i, (n i : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) := by
  let B : ℝ := ∑' n, (weight n)⁻¹ ^ 2
  have hB : 0 < B := by
    have h := summable_inverse_weight_sq.le_tsum (0 : Modes) (fun _ _ => sq_nonneg _)
    have hone : (weight (0 : Modes))⁻¹ ^ 2 = 1 := by simp
    rw [hone] at h
    exact zero_lt_one.trans_le h
  let C : ℝ := B ^ (1 / 4 : ℝ)
  have hC : 0 < C := Real.rpow_pos_of_pos hB _
  refine ⟨C, hC, fun f hf => ?_⟩
  let E : ℝ := ∑' n : Modes, weight n * ‖coeff f n‖ ^ 2
  let P (S : Finset Modes) := cellFourierPolynomial S (coeff f)
  have hbound (S : Finset Modes) : eLpNorm (P S) 4 μcell ≤ ENNReal.ofReal (C * Real.sqrt E) := by
    refine (finite_polynomial_L4 S (coeff f)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hf.2.sum_le_tsum S (fun _ _ => by positivity))) hC.le
  have hnorm : eLpNorm f 4 μcell ≤ ENNReal.ofReal (C * Real.sqrt E) :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) (polynomial_tendstoInMeasure hf.1)
      (fun S => (P S).continuous.aestronglyMeasurable)
  have hmem : MemLp f 4 μcell := hnorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.sqrt_nonneg _)))

/-- Membership in the cell's existing Fourier H¹ space gives `L⁴(μcell)`. -/
theorem memLp_four_of_memH1 {f : Cell → ℂ} (hf : MemH1 f) : MemLp f 4 μcell :=
  let ⟨_, _, h⟩ := fourier_h1_lpNorm_four
  (h f hf).1

end ThermalCrystals
