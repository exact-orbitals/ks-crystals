module

public import ThermalCrystals.FermiDirac
public import ThermalCrystals.LatticeSums

/-! Thermal moments of the energy at chemical potential zero are bounded by powers of the
Fermi–Dirac occupation. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.BottomLower

/-- Polynomial moments are bounded by an exponential on the positive half-line. -/
theorem polynomial_exp_bound {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ^ r * Real.exp (-b * t) ≤ C := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r b hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  let f : ℝ → ℝ := fun t => t ^ r * Real.exp (-b * t)
  have hc : Continuous f :=
    (continuous_id.rpow_const (fun _ => Or.inr hr)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (max T 0)) hc.continuousOn
  refine ⟨max D 1, le_trans zero_le_one (le_max_right _ _), fun t ht0 => ?_⟩
  by_cases h : t ≤ max T 0
  · exact (le_abs_self (f t)).trans ((hD t ⟨ht0, h⟩).trans (le_max_left _ _))
  · exact (hT t (le_trans (le_max_left _ _) (le_of_not_ge h))).le.trans (le_max_right _ _)

/-- At `μ = 0` the Fermi–Dirac occupation is at most `2 exp(-β max(ε, 0))`. -/
theorem fd_le_exp_positive {β : ℝ} (ε : ℝ) :
    fd β 0 ε ≤ 2 * Real.exp (-β * max ε 0) := by
  by_cases h : ε ≤ 0
  · rw [max_eq_right h]
    simpa using (fd_lt_two β 0 ε).le
  · rw [max_eq_left (le_of_not_ge h)]
    simpa [mul_assoc, neg_mul] using fd_le_two_exp β 0 ε

/-- Every moment of the positive part of the energy, weighted by the occupation, is bounded by the
power `q < 1` of the occupation. -/
theorem fd_positive_moment_bound {β q r : ℝ} (hβ : 0 < β) (hq : q < 1)
    (hr : 0 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ,
      fd β 0 ε * (max ε 0) ^ r ≤ C * (fd β 0 ε) ^ q := by
  obtain ⟨D, hD0, hD⟩ := polynomial_exp_bound hr (mul_pos hβ (sub_pos.mpr hq))
  refine ⟨2 ^ (1 - q) * D, by positivity, fun ε => ?_⟩
  have hf := fd_pos β 0 ε
  have hpow := Real.rpow_le_rpow hf.le (fd_le_exp_positive ε) (sub_nonneg.mpr hq.le)
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at hpow
  have he : (-β * max ε 0) * (1 - q) = -(β * (1 - q)) * max ε 0 := by ring
  rw [he] at hpow
  have hfactor : fd β 0 ε = (fd β 0 ε) ^ q * (fd β 0 ε) ^ (1 - q) := by
    rw [← Real.rpow_add hf, show q + (1 - q) = 1 by ring, Real.rpow_one]
  calc
    fd β 0 ε * max ε 0 ^ r =
        (fd β 0 ε) ^ q * ((fd β 0 ε) ^ (1 - q) * max ε 0 ^ r) := by
      linear_combination (max ε 0 ^ r) * hfactor
    _ ≤ (fd β 0 ε) ^ q * ((2 ^ (1 - q) *
        Real.exp (-(β * (1 - q)) * max ε 0)) * max ε 0 ^ r) := by gcongr
    _ = (fd β 0 ε) ^ q * (2 ^ (1 - q) *
        (max ε 0 ^ r * Real.exp (-(β * (1 - q)) * max ε 0))) := by ring
    _ ≤ (fd β 0 ε) ^ q * (2 ^ (1 - q) * D) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hD _ (le_max_right _ _)) (by positivity)) (by positivity)
    _ = _ := by ring

end ThermalCrystals.BottomLower
