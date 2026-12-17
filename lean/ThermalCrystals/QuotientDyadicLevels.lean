import ThermalCrystals.InteriorLocalEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Quantitative level-set shrinkage for the physical-ball quotient estimate. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Interior

/-- In dimension three the physical volume uses Euclidean Lebesgue measure. -/
theorem physical_ball_volume (c : Phys) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = (Real.pi * 4 / 3) * r^3 := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Telescoping on the actual decreasing superlevel masses. -/
theorem sum_level_drops {a : ℕ → ℝ} (N : ℕ) :
    ∑ i ∈ Finset.range N, (a i - a (i+1)) = a 0 - a N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih]; ring

/-- The volume cancellation after the strip inequality and Caccioppoli estimate.
Here s is the level spacing, A the high-level mass, and T the half-open strip mass. -/
theorem one_level_shrink {r s V A T E C : ℝ} (_hr : 0 < r) (hs : 0 < s) (hV : 0 < V)
    (hA : 0 ≤ A) (hT : 0 ≤ T)  (hE : 0 ≤ E) (_hC : 0 ≤ C)
    (hstrip : s * (V/2) * A ≤ 16*r*V*Real.sqrt E*Real.sqrt T)
    (henergy : E ≤ C*s^2*r) :
    A^2 ≤ (1024*C)*r^3*T := by
  have h : s*A ≤ 32*r*Real.sqrt E*Real.sqrt T := by
    apply (mul_le_mul_iff_left₀ hV).mp
    nlinarith only [hstrip]
  have hsq := pow_le_pow_left₀ (mul_nonneg hs.le hA) h 2
  simp only [mul_pow,Real.sq_sqrt hE,Real.sq_sqrt hT] at hsq
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp
  nlinarith only [hsq,mul_le_mul_of_nonneg_right henergy (mul_nonneg (sq_nonneg r) hT)]

/-- A fixed number of dyadic steps, determined by the ellipticity and desired
relative volume, makes the last superlevel small independently of radius. -/
theorem choose_level_count {C ν : ℝ} (hν : 0 < ν) :
    ∃ N : ℕ, 0 < N ∧ ∀ {r : ℝ} (_hr : 0 < r) {a : ℕ → ℝ}, Antitone a →
      (∀ i, 0 ≤ a i) → a 0 ≤ (Real.pi*4/3)*r^3 →
      (∀ i < N, a (i+1)^2 ≤ C*r^3*(a i-a (i+1))) → a N ≤ ν*r^3 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C*(Real.pi*4/3)/ν^2)
  let N := n+1
  have hN : 0 < N := Nat.succ_pos _
  refine ⟨N,hN,?_⟩
  intro r hr a ha hnon hfirst hstep
  have hsize : C*(Real.pi*4/3) ≤ (N:ℝ)*ν^2 := by
    have hh := (div_lt_iff₀ (sq_pos_of_pos hν)).mp hn
    exact hh.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (sq_nonneg ν))
  have hsum : (N:ℝ)*(a N)^2 ≤ C*r^3*(a 0-a N) := by
    calc (N:ℝ)*(a N)^2 = ∑ i ∈ Finset.range N, (a N)^2 := by simp
         _ ≤ ∑ i ∈ Finset.range N, C*r^3*(a i-a (i+1)) := by
           apply Finset.sum_le_sum
           intro i hi
           have hiN := Finset.mem_range.mp hi
           exact (pow_le_pow_left₀ (hnon _) (ha (Nat.succ_le_of_lt hiN)) 2).trans (hstep i hiN)
         _ = _ := by rw [← Finset.mul_sum,sum_level_drops]
  by_cases hC : 0 ≤ C
  · have ha₀ : a 0 - a N ≤ (Real.pi*4/3)*r^3 := by linarith only [hfirst,hnon N]
    have hr6 : 0 ≤ r^3*r^3 := by positivity
    have hnR : (0:ℝ) < N := by exact_mod_cast hN
    have hsq : (a N)^2 ≤ (ν*r^3)^2 := by
      apply (mul_le_mul_iff_right₀ hnR).mp
      nlinarith only [hsum,mul_le_mul_of_nonneg_left ha₀ (mul_nonneg hC (pow_nonneg hr.le 3)),
        mul_le_mul_of_nonneg_right hsize hr6]
    exact (sq_le_sq₀ (hnon _) (by positivity)).mp hsq
  · have hzero := hstep 0 hN
    have hd : C*r^3*(a 0-a 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by positivity)) (sub_nonneg.mpr (ha (by decide)))
    have : a 1 = 0 := by nlinarith only [hzero,hd]
    have := ha (show 1 ≤ N from hN)
    nlinarith [mul_nonneg hν.le (pow_nonneg hr.le 3)]

end ThermalCrystals.Interior
