import ThermalCrystals.GroundMoserIteration

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ThermalCrystals.Moser

/-- Uniform bounds on true finite moments along one geometric progression give
an almost-everywhere bound even if no initial essential bound is available. -/
theorem ae_le_of_momentRoot_geometric {f : Cell → ℝ} {b K : ℝ} (hb : 0 < b)
    (hK : 0 ≤ K) (hf : ∀ᵐ x ∂μcell, 0 ≤ f x)
    (hmem : ∀ k : ℕ, MemLp f (ENNReal.ofReal (b*3^k)) μcell)
    (hbound : ∀ k : ℕ, momentRoot f (b*3^k) ≤ K) :
    ∀ᵐ x ∂μcell, f x ≤ K := by
  have level (y : ℝ) (hy : K < y) : ∀ᵐ x ∂μcell, f x ≤ y := by
    let s := {x | ENNReal.ofReal y ≤ ‖f x‖ₑ}
    have hy0 : 0 < y := hK.trans_lt hy
    have hz : μcell s = 0 := by
      by_contra hm
      have hmpos : 0 < (μcell s).toReal := ENNReal.toReal_pos hm (measure_ne_top _ _)
      have hbl (k : ℕ) : y * (μcell s).toReal ^ (1/(b*3^k)) ≤ K := by
        let p := b * (3:ℝ)^k
        have hp : 0 < p := by dsimp [p]; positivity
        have h := mul_meas_ge_le_pow_eLpNorm' (f := f) (p := ENNReal.ofReal p) μcell
          (by positivity) ENNReal.ofReal_ne_top (ENNReal.ofReal y)
        rw [ENNReal.toReal_ofReal hp.le] at h
        change (ENNReal.ofReal y)^p * μcell s ≤ (eLpNorm f (ENNReal.ofReal p) μcell)^p at h
        have hr := ENNReal.rpow_le_rpow h (show 0 ≤ 1/p by positivity)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hr
        have hreal := ENNReal.toReal_mono (hmem k).eLpNorm_ne_top hr
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hy0.le, ← ENNReal.toReal_rpow,
          toReal_eLpNorm, ← momentRoot_eq_lpNorm hp (hmem k).aestronglyMeasurable hf] at hreal
        exact hreal.trans (hbound k)
      have hrec : Tendsto (fun k : ℕ => 1/(b*3^k)) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0:ℝ)≤1/3 by norm_num) (show (1/3:ℝ)<1 by norm_num)).const_mul (1/b)
        simpa only [div_pow, one_pow, mul_zero, show ∀ n : ℕ, (1:ℝ)/(b*3^n) = (1/b)*(1/3^n) by
          intro n; ring] using h
      have hlim := tendsto_const_nhds (x := y) |>.mul
        ((Real.continuousAt_const_rpow (b:=0) hmpos.ne').tendsto.comp hrec)
      have hcontra : y ≤ K := by simpa using le_of_tendsto' hlim hbl
      exact hy.not_ge hcontra
    have hn : ∀ᵐ x ∂μcell, x ∉ s := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hn, hf] with x hx hfx
    by_contra! hxy
    apply hx
    change ENNReal.ofReal y ≤ ‖f x‖ₑ
    simpa only [← ofReal_norm, Real.norm_of_nonneg hfx] using ENNReal.ofReal_le_ofReal hxy.le
  have hseq : ∀ n : ℕ, ∀ᵐ x ∂μcell, f x ≤ K + 1/((n:ℝ)+1) :=
    fun n => level _ (lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.2 hseq] with x hx
  have hlim := tendsto_const_nhds (x:=K) |>.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  simpa using ge_of_tendsto' hlim hx

theorem inverse_iteration {f : Cell → ℝ} {C t b : ℝ} (hC : 0 < C) (ht : 0 ≤ t)
    (hb : 0 < b) (hf : ∀ᵐ x ∂μcell, 0 ≤ f x)
    (hmem : ∀ k : ℕ, MemLp f (ENNReal.ofReal (b*3^k)) μcell)
    (hstep : ∀ k : ℕ, let p := b*3^k
      momentRoot f (3*p) ≤ (C*(1+p)^t)^(1/p)*momentRoot f p) :
    ∀ᵐ x ∂μcell, f x ≤ inverseConstant C t b * momentRoot f b := by
  apply ae_le_of_momentRoot_geometric hb _ hf hmem (inverse_moment_iteration hC ht hb hf hstep)
  exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg
    (integral_nonneg_of_ae (hf.mono fun _ hx => Real.rpow_nonneg hx _)) _)

theorem momentRoot_inv {z : Cell → ℝ} (hz : ∀ᵐ x ∂μcell, 0 ≤ z x) (b : ℝ) :
    momentRoot (fun x => (z x)⁻¹) b = (∫ x, z x ^ (-b) ∂μcell) ^ (1/b) := by
  unfold momentRoot
  congr 1
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [Real.inv_rpow hx, Real.rpow_neg hx]

/-- Application to a regularized ground state. Essential boundedness of its
inverse may depend on the regularization; the conclusion's constant does not. -/
theorem ground_inverse_iteration {z : Cell → ℝ} {C t b : ℝ} (hC : 0 < C) (ht : 0 ≤ t)
    (hb : 0 < b) (hz : ∀ᵐ x ∂μcell, 0 ≤ z x) (hm : MemLp (fun x => (z x)⁻¹) ∞ μcell)
    (hstep : ∀ k : ℕ, let p := b*3^k
      momentRoot (fun x => (z x)⁻¹) (3*p) ≤
        (C*(1+p)^t)^(1/p)*momentRoot (fun x => (z x)⁻¹) p) :
    ∀ᵐ x ∂μcell, (z x)⁻¹ ≤ inverseConstant C t b * (∫ x, z x ^ (-b) ∂μcell) ^ (1/b) := by
  rw [← momentRoot_inv hz]
  exact inverse_iteration hC ht hb (hz.mono fun _ hx => inv_nonneg.mpr hx)
    (fun _ => hm.mono_exponent le_top) hstep

/-- Converts the raw integral estimate produced by the form test to a root
estimate. This includes the fractional positive exponents below one. -/
theorem momentRoot_step {f : Cell → ℝ} (hf : ∀ᵐ x ∂μcell, 0 ≤ f x)
    {p D : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    (h : (∫ x, f x ^ (3*p) ∂μcell) ^ (1/3:ℝ) ≤ D * (∫ x, f x ^ p ∂μcell)) :
    momentRoot f (3*p) ≤ D ^ (1/p) * momentRoot f p := by
  have hn (a : ℝ) : 0 ≤ ∫ x, f x ^ a ∂μcell :=
    integral_nonneg_of_ae (hf.mono fun _ hx => Real.rpow_nonneg hx _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (hn _) _) h (show 0 ≤ 1/p by positivity)
  rw [← Real.rpow_mul (hn _), Real.mul_rpow hD (hn _)] at hh
  simpa only [momentRoot, show (1/3:ℝ)*(1/p) = 1/(3*p) by ring] using hh

/-- Direct inputs are the two signs of the raw power estimate. -/
theorem ground_inverse_of_raw {z : Cell → ℝ} {C t b : ℝ} (hC : 0 < C) (ht : 0 ≤ t)
    (hb : 0 < b) (hz : ∀ᵐ x ∂μcell, 0 ≤ z x) (hm : MemLp (fun x => (z x)⁻¹) ∞ μcell)
    (hstep : ∀ k : ℕ, let p := b*3^k
      (∫ x, z x ^ (3*(-p)) ∂μcell) ^ (1/3:ℝ) ≤
        C*(1+|-p|)^t*(∫ x, z x ^ (-p) ∂μcell)) :
    ∀ᵐ x ∂μcell, (z x)⁻¹ ≤ inverseConstant C t b * (∫ x, z x ^ (-b) ∂μcell) ^ (1/b) := by
  apply ground_inverse_iteration hC ht hb hz hm
  intro k
  let p := b*(3:ℝ)^k
  have hp : 0 < p := by dsimp [p]; positivity
  have hi (q : ℝ) : (∫ x, (z x)⁻¹ ^ q ∂μcell) = ∫ x, z x ^ (-q) ∂μcell := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [Real.inv_rpow hx, Real.rpow_neg hx]
  apply momentRoot_step (hz.mono fun _ hx => inv_nonneg.mpr hx) hp (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
  rw [hi,hi]
  simpa only [p,abs_neg,abs_of_nonneg hp.le, mul_neg] using hstep k

theorem positive_of_raw {z : Cell → ℝ} {C t : ℝ} (hC : 0 < C)
    (hz : ∀ᵐ x ∂μcell, 0 ≤ z x) (k : ℕ)
    (hstep : ∀ j ≤ k, let p := smallPower j
      (∫ x, z x ^ (3*p) ∂μcell) ^ (1/3:ℝ) ≤
        C*(1+|p|)^t*(∫ x, z x ^ p ∂μcell)) :
    momentRoot z 2 ≤
      (∏ j ∈ Finset.range (k+1), (C*(1+|smallPower j|)^t)^(1/smallPower j)) *
      momentRoot z (smallPower k) := by
  apply finite_positive_iteration
  · intro j
    positivity
  · intro j hj
    exact momentRoot_step hz (smallPower_pos _) (by positivity) (hstep j hj)

end ThermalCrystals.Moser
