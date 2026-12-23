module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Minkowski's inequality for countable sums of nonnegative functions

For `1 ≤ p`, `(∫ (∑ f_n)^p)^{1/p} ≤ ∑ (∫ f_n^p)^{1/p}`. The file also contains the comparison of
the `3/2` and the cubic moment on a probability space. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.ForceBalance

/-- Minkowski's inequality for the first `K` functions of a sequence. -/
theorem lintegral_finsum_Lp_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 1 ≤ p)
    (f : ℕ → α → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) μ) (K : ℕ) :
    (∫⁻ x, (∑ n ∈ Finset.range K, f n x) ^ p ∂μ) ^ (1/p) ≤
      ∑ n ∈ Finset.range K, (∫⁻ x, f n x ^ p ∂μ) ^ (1/p) := by
  have p0 : 0 < p := lt_of_lt_of_le one_pos hp
  induction K with
  | zero =>
    simp [ENNReal.zero_rpow_of_pos p0, p0]
  | succ K ih =>
    simp only [Finset.sum_range_succ]
    have m : AEMeasurable (fun x => ∑ n ∈ Finset.range K, f n x) μ :=
      Finset.aemeasurable_fun_sum _ fun n _ => hf n
    calc _ = (∫⁻ x, ((fun x => ∑ n ∈ Finset.range K, f n x) + f K) x ^ p ∂μ) ^ (1/p) := rfl
      _ ≤ _ := ENNReal.lintegral_Lp_add_le m (hf K) hp
      _ ≤ _ := by gcongr

/-- **Minkowski's inequality** for a countable sum. -/
theorem lintegral_tsum_Lp_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 1 ≤ p)
    (f : ℕ → α → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) μ) :
    (∫⁻ x, (∑' n, f n x) ^ p ∂μ) ^ (1/p) ≤ ∑' n, (∫⁻ x, f n x ^ p ∂μ) ^ (1/p) := by
  have p0 : 0 < p := lt_of_lt_of_le one_pos hp
  let s : ℕ → α → ℝ≥0∞ := fun K x => ∑ n ∈ Finset.range K, f n x
  have mono : Monotone s := fun K L h x =>
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have pt (x : α) : (∑' n, f n x) ^ p = ⨆ K, s K x ^ p := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos p0]
  have ms (K : ℕ) : AEMeasurable (fun x => s K x ^ p) μ :=
    (Finset.aemeasurable_fun_sum _ fun n _ => hf n).pow_const p
  have mono' : Monotone fun K x => s K x ^ p := fun K L h x =>
    ENNReal.rpow_le_rpow (mono h x) p0.le
  rw [lintegral_congr pt, lintegral_iSup' ms (ae_of_all _ fun x K L h => mono' h x),
    ENNReal.iSup_rpow_of_pos (one_div_pos.mpr p0)]
  refine iSup_le fun K => (lintegral_finsum_Lp_le hp f hf K).trans ?_
  exact sum_le_tsum _

/-- On a probability space the `3/2` moment is at most the square root of the cubic moment. -/
theorem lintegral_rpow_three_halves_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ^ (3/2:ℝ) ∂μ) ≤ (∫⁻ x, g x ^ (3:ℝ) ∂μ) ^ (1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    (hg.pow_const (3/2:ℝ)) (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have e (x : α) : (g x ^ (3/2:ℝ)) ^ (2:ℝ) = g x ^ (3:ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [e] at h
  simpa using h

/-- Minkowski's inequality for a sum over a finite set. -/
theorem lintegral_finset_Lp_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 1 ≤ p)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1/p) ≤ ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1/p) := by
  classical
  have p0 : 0 < p := lt_of_lt_of_le one_pos hp
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos p0, p0]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hs : ∀ i ∈ s, AEMeasurable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have m : AEMeasurable (fun x => ∑ i ∈ s, f i x) μ := Finset.aemeasurable_fun_sum _ hs
    calc _ = (∫⁻ x, (f j + fun x => ∑ i ∈ s, f i x) x ^ p ∂μ) ^ (1/p) := rfl
      _ ≤ _ := ENNReal.lintegral_Lp_add_le (hf j (Finset.mem_insert_self j s)) m hp
      _ ≤ _ := by gcongr; exact ih hs

/-- A constant factor comes out of the `L^p` norm. -/
theorem lintegral_const_mul_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 0 < p)
    (c : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, (c * f x) ^ p ∂μ) ^ (1/p) = c * (∫⁻ x, f x ^ p ∂μ) ^ (1/p) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end ThermalCrystals.ForceBalance
