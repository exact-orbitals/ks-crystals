module

public import ThermalCrystals.Ground.OneHoleEvenMomentPeriodicCalculus

/-! # Nonlinear quartic tests on a smooth periodic gradient field -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground

open Interacting PeriodicTest

namespace QuarticTests

variable {S : Lattice}

/-- A vector field with three smooth periodic scalar components. -/
private abbrev Field (S : Lattice) := Fin 3 → PeriodicTest S

/-- Squared Euclidean magnitude of the field. -/
private def sqMag (Y : Field S) : PeriodicTest S := sum fun i => mul (Y i) (Y i)

/-- The coefficient from differentiating the even power of the field. -/
private def coef (r : ℕ) : ℝ := 2 * ((r : ℝ) + 1)

/-- The periodic weight |Y|^(2r+2). -/
private def weight (Y : Field S) (r : ℕ) : PeriodicTest S := pow (sqMag Y) (r+1)

/-- The conjugate nonlinear flux |Y|^(2r+2) Y. -/
private def flux (Y : Field S) (r : ℕ) (i : Fin 3) : PeriodicTest S := mul (weight Y r) (Y i)

/-- The divergence of the vector field Y. -/
private def divY (Y : Field S) (θ : Cell) := ∑ i, d i (Y i) θ

/-- The divergence of its nonlinear flux. -/
private def divFlux (Y : Field S) (r : ℕ) (θ : Cell) := ∑ i, d i (flux Y r i) θ

/-- Squared Frobenius norm of the Jacobian of Y. -/
private def jacSq (Y : Field S) (θ : Cell) := ∑ i, ∑ j, (d j (Y i) θ)^2

/-- Half the j-th Cartesian derivative of the squared field magnitude. -/
private def rad (Y : Field S) (j : Fin 3) (θ : Cell) := ∑ i, Y i θ * d j (Y i) θ

/-- The field paired with half the gradient of its squared magnitude. -/
private def radTrace (Y : Field S) (θ : Cell) := ∑ j, Y j θ * rad Y j θ

/-- The Jacobian pairing of the field with its nonlinear flux. -/
private def work (Y : Field S) (r : ℕ) (θ : Cell) := ∑ i, ∑ j, d j (flux Y r i) θ * d j (Y i) θ

private theorem weight_apply (Y : Field S) (r : ℕ) (θ : Cell) :
    weight Y r θ = ((∑ i, (Y i θ)^2))^(r+1) := by simp only [weight, sqMag, pow_apply, mul_apply, sum_apply, pow_two]

private theorem sqMag_pos (Y : Field S) (θ : Cell) : 0 ≤ sqMag Y θ := by
  simp only [sqMag, sum_apply, mul_apply]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (Y i θ)

private theorem jacSq_pos (Y : Field S) (θ : Cell) : 0 ≤ jacSq Y θ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem d_sqMag (Y : Field S) (j : Fin 3) (θ : Cell) :
    d j (sqMag Y) θ = 2 * rad Y j θ := by
  rw [sqMag, d_sum, rad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [d_mul]; ring

private theorem d_weight (Y : Field S) (r : ℕ) (j : Fin 3) (θ : Cell) :
    d j (weight Y r) θ = (coef r * (sqMag Y θ)^r) * rad Y j θ := by
  rw [weight, d_pow_succ, d_sqMag]
  unfold coef
  ring

private theorem d_flux (Y : Field S) (r : ℕ) (i j : Fin 3) (θ : Cell) :
    d j (flux Y r i) θ = weight Y r θ * d j (Y i) θ + (coef r * (sqMag Y θ)^r) * (Y i θ * rad Y j θ) := by
  rw [flux, d_mul, d_weight]
  ring

private theorem flux_div (Y : Field S) (r : ℕ) (θ : Cell) :
    divFlux Y r θ = weight Y r θ * divY Y θ + coef r * (sqMag Y θ)^r * radTrace Y θ := by
  simp only [divFlux, divY, radTrace, d_flux, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem work_ge_dirichlet (Y : Field S) (r : ℕ) (θ : Cell) :
    weight Y r θ * jacSq Y θ ≤ work Y r θ := by
  have hj (j : Fin 3) :
      (∑ i, d j (flux Y r i) θ * d j (Y i) θ) =
        weight Y r θ * (∑ i, (d j (Y i) θ)^2) + (coef r * (sqMag Y θ)^r) * (rad Y j θ)^2 := by
    have he (i : Fin 3) :
        d j (flux Y r i) θ * d j (Y i) θ = weight Y r θ * (d j (Y i) θ)^2 +
          ((coef r * (sqMag Y θ)^r) * rad Y j θ) * (Y i θ * d j (Y i) θ) := by
      rw [d_flux]
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ + ((coef r * (sqMag Y θ)^r) * rad Y j θ) * rad Y j θ = _
    ring
  unfold jacSq work
  rw [Finset.sum_comm (f := fun i j => (d j (Y i) θ)^2),
    Finset.sum_comm (f := fun i j => d j (flux Y r i) θ * d j (Y i) θ)]
  simp only [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by unfold coef; positivity) (pow_nonneg (sqMag_pos Y θ) _))
    (Finset.sum_nonneg fun j _ => sq_nonneg _))

private theorem abs_jac_le (Y : Field S) (i j : Fin 3) (θ : Cell) :
    |d j (Y i) θ| ≤ Real.sqrt (jacSq Y θ) := by
  apply (Real.le_sqrt (abs_nonneg _) (jacSq_pos Y θ)).2
  rw [sq_abs]
  refine (Finset.single_le_sum (f := fun j => (d j (Y i) θ)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, (d j (Y i) θ)^2)
    (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem abs_comp_mul_le (Y : Field S) (i j : Fin 3) (θ : Cell) :
    |Y i θ * Y j θ| ≤ sqMag Y θ := by
  have h (k : Fin 3) : (Y k θ)^2 ≤ sqMag Y θ := by
    simp only [sqMag, sum_apply, mul_apply, ← pow_two]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (Y j θ)) (Finset.mem_univ k)
  rw [abs_mul]
  nlinarith only [h i, h j, sq_nonneg (|Y i θ| - |Y j θ|), sq_abs (Y i θ), sq_abs (Y j θ)]

private theorem abs_div_le (Y : Field S) (θ : Cell) :
    |divY Y θ| ≤ 3 * Real.sqrt (jacSq Y θ) := by
  unfold divY
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => abs_jac_le Y i i θ
  simpa using h

private theorem abs_radTrace_le (Y : Field S) (θ : Cell) :
    |radTrace Y θ| ≤ 9 * sqMag Y θ * Real.sqrt (jacSq Y θ) := by
  have ht (i j : Fin 3) :
      |Y j θ * (Y i θ * d j (Y i) θ)| ≤ sqMag Y θ * Real.sqrt (jacSq Y θ) := by
    rw [← mul_assoc, abs_mul]
    exact mul_le_mul (abs_comp_mul_le Y j i θ) (abs_jac_le Y i j θ) (abs_nonneg _) (sqMag_pos Y θ)
  have h (j : Fin 3) : |Y j θ * rad Y j θ| ≤ 3 * (sqMag Y θ * Real.sqrt (jacSq Y θ)) := by
    rw [rad, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs ..).trans (by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i j))
  unfold radTrace
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  exact hs.trans_eq (by ring)

private theorem abs_flux_div_le (Y : Field S) (r : ℕ) (θ : Cell) :
    |divFlux Y r θ| ≤ (3+9*coef r) * (weight Y r θ * Real.sqrt (jacSq Y θ)) := by
  rw [flux_div]
  have h1 := mul_le_mul_of_nonneg_left (abs_div_le Y θ)
    (show 0 ≤ weight Y r θ by rw [weight_apply]; positivity)
  have h2 := mul_le_mul_of_nonneg_left (abs_radTrace_le Y θ)
    (show 0 ≤ coef r * (sqMag Y θ)^r from
      mul_nonneg (by unfold coef; positivity) (pow_nonneg (sqMag_pos Y θ) _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ weight Y r θ by rw [weight_apply]; positivity),
    abs_of_nonneg (show 0 ≤ coef r * (sqMag Y θ)^r from
      mul_nonneg (by unfold coef; positivity) (pow_nonneg (sqMag_pos Y θ) _))]
  simp only [weight, pow_apply, pow_succ] at h1 ⊢
  nlinarith only [h1, h2]

private theorem continuous_fintest {f : Fin 3 → Cell → ℝ} (h : ∀ i, Continuous (f i)) :
    Continuous (fun θ => ∑ i, f i θ) :=
  continuous_finsetSum _ fun i _ => h i

private theorem integrable_test {f : Cell → ℝ} (h : Continuous f) : Integrable f μcell :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem continuous_divFlux (Y : Field S) (r : ℕ) : Continuous (divFlux Y r) :=
  continuous_fintest fun i => (d i (flux Y r i)).continuous

private theorem continuous_jacSq (Y : Field S) : Continuous (jacSq Y) :=
  continuous_fintest fun i => continuous_fintest fun j => (d j (Y i)).continuous.pow 2

private theorem continuous_work (Y : Field S) (r : ℕ) : Continuous (work Y r) :=
  continuous_fintest fun i => continuous_fintest fun j =>
    (d j (flux Y r i)).continuous.mul (d j (Y i)).continuous

private theorem continuous_radTrace (Y : Field S) : Continuous (radTrace Y) :=
  continuous_fintest fun j => (Y j).continuous.mul
    (continuous_fintest fun i => (Y i).continuous.mul (d j (Y i)).continuous)

private theorem int_divFlux_zero (Y : Field S) (r : ℕ) : (∫ θ, divFlux Y r θ ∂μcell) = 0 := by
  unfold divFlux
  rw [integral_finsetSum _ (fun i _ => integrable_test (d i (flux Y r i)).continuous)]
  simp_rw [d_mean, Finset.sum_const_zero]

private theorem int_fin3_fin3 (f : Fin 3 → Fin 3 → Cell → ℝ)
    (hf : ∀ i j, Integrable (f i j) μcell) :
    (∫ θ, ∑ i, ∑ j, f i j θ ∂μcell) = ∑ i, ∑ j, ∫ θ, f i j θ ∂μcell := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hf i j)

private theorem work_int_eq_trace (Y : Field S) (r : ℕ)
    (hsym : ∀ i j θ, d j (Y i) θ = d i (Y j) θ) :
    (∫ θ, work Y r θ ∂μcell) = ∫ θ, divFlux Y r θ * divY Y θ ∂μcell := by
  have he (i j : Fin 3) :
      (∫ θ, d j (flux Y r i) θ * d j (Y i) θ ∂μcell) =
        ∫ θ, d i (flux Y r i) θ * d j (Y j) θ ∂μcell := by
    calc
      _ = ∫ θ, d j (flux Y r i) θ * d i (Y j) θ ∂μcell := by simp only [hsym i j]
      _ = -(∫ θ, d i (d j (flux Y r i)) θ * Y j θ ∂μcell) := ibp i (d j (flux Y r i)) (Y j)
      _ = -(∫ θ, Y j θ * d j (d i (flux Y r i)) θ ∂μcell) := by
        simp only [d_comm i j (flux Y r i), mul_comm]
      _ = ∫ θ, d j (Y j) θ * d i (flux Y r i) θ ∂μcell := by
        rw [ibp j (Y j) (d i (flux Y r i)), neg_neg]
      _ = _ := by simp only [mul_comm]
  calc
    _ = ∑ i, ∑ j, ∫ θ, d j (flux Y r i) θ * d j (Y i) θ ∂μcell :=
      int_fin3_fin3 _ (fun i j => integrable_test ((d j (flux Y r i)).continuous.mul (d j (Y i)).continuous))
    _ = ∑ i, ∑ j, ∫ θ, d i (flux Y r i) θ * d j (Y j) θ ∂μcell :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = ∫ θ, ∑ i, ∑ j, d i (flux Y r i) θ * d j (Y j) θ ∂μcell :=
      (int_fin3_fin3 _ (fun i j => integrable_test ((d i (flux Y r i)).continuous.mul (d j (Y j)).continuous))).symm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, divFlux, divY]

private theorem evenMoment_cell_cauchy {f g : Cell → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ θ, 0 ≤ f θ) (hg0 : ∀ θ, 0 ≤ g θ) :
    (∫ θ, f θ * g θ ∂μcell) ≤
      Real.sqrt ((∫ θ, f θ ^ 2 ∂μcell) * (∫ θ, g θ ^ 2 ∂μcell)) := by
  have hF : MemLp f (ENNReal.ofReal 2) μcell := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hG : MemLp g (ENNReal.ofReal 2) μcell := hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μcell) Real.HolderConjugate.two_two
    (ae_of_all _ hf0) (ae_of_all _ hg0) hF hG
  rw [Real.sqrt_mul (integral_nonneg fun θ => sq_nonneg (f θ))]
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

private theorem int_div_work (Y : Field S) (r : ℕ) (n : C(Cell, ℝ)) (k ρ : ℝ)
    (hsym : ∀ i j θ, d j (Y i) θ = d i (Y j) θ)
    (hdiv : ∀ θ, divY Y θ = k * (ρ - n θ)) :
    (∫ θ, work Y r θ ∂μcell) = -k * ∫ θ, n θ * divFlux Y r θ ∂μcell := by
  rw [work_int_eq_trace Y r hsym]
  calc
    _ = ∫ θ, (k*ρ) * divFlux Y r θ - k * (n θ * divFlux Y r θ) ∂μcell := by
      apply integral_congr_ae
      exact ae_of_all _ fun θ => by
        change divFlux Y r θ * divY Y θ =
          (k*ρ) * divFlux Y r θ - k * (n θ * divFlux Y r θ)
        rw [hdiv]
        ring
    _ = _ := by
      have hi : Integrable (fun θ => n θ * divFlux Y r θ) μcell :=
        integrable_test (n.continuous.mul (continuous_divFlux Y r))
      rw [integral_sub ((integrable_test (continuous_divFlux Y r)).const_mul (k*ρ)) (hi.const_mul k),
        integral_const_mul, integral_const_mul, int_divFlux_zero]
      ring

private theorem int_div_weight (Y : Field S) (r : ℕ) (n : C(Cell, ℝ)) (k ρ : ℝ)
    (hdiv : ∀ θ, divY Y θ = k * (ρ - n θ)) :
    k * (ρ * (∫ θ, weight Y r θ ∂μcell) - ∫ θ, n θ * weight Y r θ ∂μcell) =
      -(∫ θ, coef r * (sqMag Y θ)^r * radTrace Y θ ∂μcell) := by
  have he : (∫ θ, divFlux Y r θ ∂μcell) =
      (∫ θ, (k*ρ) * weight Y r θ - k * (n θ * weight Y r θ) ∂μcell) +
        ∫ θ, (coef r * (sqMag Y θ)^r) * radTrace Y θ ∂μcell := by
    calc
      _ = ∫ θ, ((k*ρ) * weight Y r θ - k * (n θ * weight Y r θ)) +
          (coef r * (sqMag Y θ)^r) * radTrace Y θ ∂μcell := by
        apply integral_congr_ae
        exact ae_of_all _ fun θ => by rw [flux_div, hdiv]; ring
      _ = _ := integral_add
        (((integrable_test (weight Y r).continuous).const_mul (k*ρ)).sub
          ((integrable_test (n.continuous.mul (weight Y r).continuous)).const_mul k))
        (integrable_test ((continuous_const.mul ((sqMag Y).continuous.pow r)).mul (continuous_radTrace Y)))
  have hi : Integrable (fun θ => n θ * weight Y r θ) μcell :=
    integrable_test (n.continuous.mul (weight Y r).continuous)
  rw [int_divFlux_zero, integral_sub ((integrable_test (weight Y r).continuous).const_mul (k*ρ))
      (hi.const_mul k), integral_const_mul, integral_const_mul] at he
  linear_combination -he

/-- Configuration-wise Gauss estimate for every even field power
`2*(r+1)`. Both nonlinear tests use the same periodic integration by
parts, with no size-dependent Poincaré constant. -/
theorem power_gauss {S : Lattice} (Y : Fin 3 → PeriodicTest S) (n : C(Cell, ℝ))
    (r : ℕ) (k ρ : ℝ) (hk : 0 < k) (hρ : 0 < ρ) (hn : ∀ θ, 0 ≤ n θ)
    (hsym : ∀ i j θ, d j (Y i) θ = d i (Y j) θ)
    (hdiv : ∀ θ, (∑ i, d i (Y i) θ) = k*(ρ - n θ)) :
    (∫ θ, ((∑ i, (Y i θ)^2))^(r+1) ∂μcell) ≤
      ((1+((3+9*(2*((r:ℝ)+1)))*k)*((9*(2*((r:ℝ)+1)))/k))/ρ)^2 *
        ∫ θ, (n θ)^2 * ((∑ i, (Y i θ)^2))^(r+1) ∂μcell := by
  let W := weight Y r
  let A : C(Cell, ℝ) := ⟨fun θ => Real.sqrt (W θ), W.continuous.sqrt⟩
  let J := jacSq Y
  let Q := ∫ θ, W θ ∂μcell
  let B := ∫ θ, (n θ)^2 * W θ ∂μcell
  let I := ∫ θ, W θ * J θ ∂μcell
  let g := fun θ => A θ * Real.sqrt (J θ)
  have hW0 (θ) : 0 ≤ W θ := pow_nonneg (sqMag_pos Y θ) _
  have hW (θ) : W θ = A θ ^ 2 := (Real.sq_sqrt (hW0 θ)).symm
  have hJ0 (θ) : 0 ≤ J θ := jacSq_pos Y θ
  have hAcc (θ) : 0 ≤ A θ := Real.sqrt_nonneg _
  have hgc : Continuous g := A.continuous.mul (continuous_jacSq Y).sqrt
  have hg0 (θ) : 0 ≤ g θ := mul_nonneg (hAcc θ) (Real.sqrt_nonneg _)
  have hI0 : 0 ≤ I := integral_nonneg fun θ => mul_nonneg (hW0 θ) (hJ0 θ)
  have hB0 : 0 ≤ B := integral_nonneg fun θ => mul_nonneg (sq_nonneg _) (hW0 θ)
  have hQ0 : 0 ≤ Q := integral_nonneg hW0
  have hCS (a : C(Cell, ℝ)) (ha0 : ∀ θ, 0 ≤ a θ) :
      (∫ θ, n θ * A θ * a θ ∂μcell) ≤ Real.sqrt (B * ∫ θ, a θ^2 ∂μcell) := by
    have h := evenMoment_cell_cauchy (n.continuous.mul A.continuous) a.continuous
      (fun θ => mul_nonneg (hn θ) (hAcc θ)) ha0
    change (∫ θ, (n θ * A θ) * a θ ∂μcell) ≤
      Real.sqrt ((∫ θ, (n θ * A θ)^2 ∂μcell) * ∫ θ, a θ^2 ∂μcell) at h
    simpa only [mul_pow, ← hW] using h
  have hBI : (∫ θ, n θ * (W θ * Real.sqrt (J θ)) ∂μcell) ≤ Real.sqrt (B * I) := by
    have h := hCS ⟨g, hgc⟩ hg0
    have hl (θ) : n θ * A θ * g θ = n θ * (W θ * Real.sqrt (J θ)) := by
      rw [hW]; dsimp [g]; ring
    have hr (θ) : g θ ^ 2 = W θ * J θ := by
      rw [hW]; dsimp [g]; rw [mul_pow, Real.sq_sqrt (hJ0 θ)]
    change (∫ θ, n θ * A θ * g θ ∂μcell) ≤ Real.sqrt (B * ∫ θ, g θ^2 ∂μcell) at h
    simpa only [hl, hr] using h
  have hBQ : (∫ θ, n θ * W θ ∂μcell) ≤ Real.sqrt (B * Q) := by
    have h := hCS A hAcc
    have hmul (θ) : n θ * A θ * A θ = n θ * W θ := by rw [hW]; ring
    simpa only [hmul, ← hW] using h
  have hIQ : (∫ θ, W θ * Real.sqrt (J θ) ∂μcell) ≤ Real.sqrt (I * Q) := by
    have h := evenMoment_cell_cauchy hgc A.continuous hg0 hAcc
    have hl (θ) : g θ * A θ = W θ * Real.sqrt (J θ) := by
      rw [hW]; dsimp [g]; ring
    have hr (θ) : g θ ^ 2 = W θ * J θ := by
      rw [hW]; dsimp [g]; rw [mul_pow, Real.sq_sqrt (hJ0 θ)]
    simpa only [hl, hr, ← hW] using h
  have hEll : I ≤ ((3+9*coef r)*k) * Real.sqrt (B*I) := by
    calc
      _ ≤ ∫ θ, work Y r θ ∂μcell :=
        integral_mono (integrable_test (W.continuous.mul (continuous_jacSq Y)))
          (integrable_test (continuous_work Y r)) (work_ge_dirichlet Y r)
      _ = ∫ θ, -k * (n θ * divFlux Y r θ) ∂μcell := by
        rw [int_div_work Y r n k ρ hsym hdiv, integral_const_mul]
      _ ≤ ∫ θ, ((3+9*coef r)*k) * (n θ * (W θ * Real.sqrt (J θ))) ∂μcell := by
        refine integral_mono
          (integrable_test (continuous_const.mul (n.continuous.mul (continuous_divFlux Y r))))
          (integrable_test (continuous_const.mul (n.continuous.mul
            (W.continuous.mul (continuous_jacSq Y).sqrt)))) fun θ => ?_
        have h := (neg_le_abs (divFlux Y r θ)).trans (abs_flux_div_le Y r θ)
        have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hk.le (hn θ))
        nlinarith only [hh]
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hBI (by unfold coef; positivity)
  have hDiv : ρ * Q ≤ Real.sqrt (B*Q) + ((9*coef r)/k) * Real.sqrt (I*Q) := by
    have hrad : -(∫ θ, coef r * (sqMag Y θ)^r * radTrace Y θ ∂μcell) ≤ (9*coef r) * Real.sqrt (I*Q) := by
      rw [← integral_neg]
      calc
        _ ≤ ∫ θ, (9*coef r) * (W θ * Real.sqrt (J θ)) ∂μcell := by
          refine integral_mono
            (integrable_test ((continuous_const.mul ((sqMag Y).continuous.pow r)).mul (continuous_radTrace Y)).neg)
            (integrable_test (continuous_const.mul (W.continuous.mul (continuous_jacSq Y).sqrt)))
            fun θ => ?_
          have h := (neg_le_abs (radTrace Y θ)).trans (abs_radTrace_le Y θ)
          have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ coef r * (sqMag Y θ)^r from
            mul_nonneg (by unfold coef; positivity) (pow_nonneg (sqMag_pos Y θ) _))
          simp only [W, weight, pow_apply, pow_succ]
          nlinarith only [hh]
        _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hIQ (by unfold coef; positivity)
    have hp : k*(ρ*Q - ∫ θ, n θ * W θ ∂μcell) ≤ (9*coef r) * Real.sqrt (I*Q) :=
      (int_div_weight Y r n k ρ hdiv).trans_le hrad
    have hq : ρ*Q - (∫ θ, n θ * W θ ∂μcell) ≤ ((9*coef r) * Real.sqrt (I*Q))/k :=
      (le_div_iff₀ hk).2 (by rw [mul_comm]; exact hp)
    rw [show ((9*coef r) * Real.sqrt (I*Q))/k = ((9*coef r)/k) * Real.sqrt (I*Q) by ring] at hq
    linarith only [hq, hBQ]
  have H := evenMoment_gauss_of_two_tests hQ0 hB0 hI0 hρ (show 0 ≤ (3+9*coef r)*k by unfold coef; positivity)
    (show 0 ≤ (9*coef r)/k by unfold coef; positivity) hEll hDiv
  simpa only [Q, B, W, weight_apply, coef] using H

end QuarticTests
end ThermalCrystals.Ground
