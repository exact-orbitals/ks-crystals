module

public import ThermalCrystals.Uniqueness.Coercivity
public import ThermalCrystals.Uniqueness.Kernel
public import ThermalCrystals.Uniqueness.Overlap
public import ThermalCrystals.Uniqueness.SpectralEnergy
public import ThermalCrystals.MeasurableEigen

/-! The sum of `e^{-tε}` over the eigenvalues of a Bloch fibre converges. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Jensen's inequality for the exponential function and a countable family of weights. -/
theorem exp_weighted_le {ι : Type*} (p y : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (hy : Summable fun i => p i * y i)
    (he : Summable fun i => p i * Real.exp (y i)) :
    Real.exp (∑' i, p i * y i) ≤ ∑' i, p i * Real.exp (y i) := by
  let m := ∑' i, p i * y i
  have ht (i : ι) : Real.exp m * (p i * y i + p i * (1-m)) ≤ p i * Real.exp (y i) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y i - m)) (Real.exp_pos m).le
    rw [← Real.exp_add] at h
    have hh : m + (y i - m) = y i := by ring
    rw [hh] at h
    have hh := mul_le_mul_of_nonneg_left h (hp i)
    nlinarith
  have hl := (hy.add (hs.summable.mul_right (1-m))).mul_left (Real.exp m)
  have hh := hl.tsum_le_tsum ht he
  rw [tsum_mul_left, hy.tsum_add (hs.summable.mul_right (1-m)), tsum_mul_right, hs.tsum_eq] at hh
  dsimp only [m] at *
  nlinarith

theorem exp_neg_weighted_le {ι : Type*} (p w : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (hw : ∀ i, 0 ≤ w i) (henergy : Summable fun i => p i * w i)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i => p i * Real.exp (-(t*w i))) ∧
    Real.exp (-(t * ∑' i, p i * w i)) ≤ ∑' i, p i * Real.exp (-(t*w i)) := by
  have he : Summable (fun i => p i * Real.exp (-(t*w i))) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (Real.exp_pos _).le)
      (fun i => by
        have hh : Real.exp (-(t*w i)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hw i])
        nlinarith [mul_le_mul_of_nonneg_left hh (hp i)]) hs.summable
  refine ⟨he,?_⟩
  have hh := exp_weighted_le p (fun i => -(t*w i)) hp hs (by
    convert henergy.mul_left (-t) using 1; funext i; ring) he
  convert hh using 1
  congr 1
  rw [← tsum_mul_left, ← tsum_neg]
  apply tsum_congr
  intro i
  ring

/-- The sum over `n ∈ ℤ³` of `e^{-t(1+|n|²)}` converges. -/
theorem summable_exp_h1_weight {t : ℝ} (ht : 0 < t) :
    Summable fun n : Fin 3 → ℤ => Real.exp (-(t * (1 + ∑ j, (n j : ℝ)^2))) := by
  convert (summable_prod_exp_neg_mul_sq ht).mul_left (Real.exp (-t)) using 1
  funext n
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem eigenbasis_fourier_row {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (n : Fin 3 → ℤ) :
    HasSum (fun i => ‖coeff (E.φ i) n‖ ^ 2) 1 := by
  have hh := canonical_parseval E (memH1_mFourier n).1
  rw [inner2_mFourier, ite_eq_left rfl, Complex.one_re] at hh
  convert hh using 1
  funext i
  have hi := E.memL2 i
  rw [← inner2_eq_coeff n (E.φ i), ← MeasurableEigen.inner_toLp_eq_inner2 (memH1_mFourier n).1 hi,
    norm_inner_symm, MeasurableEigen.inner_toLp_eq_inner2 hi (memH1_mFourier n).1]

/-- If the form bounds the H¹ norm, then the sum of `e^{-tε}` over the eigenvalues converges.
Jensen's inequality is applied to the Fourier coefficients of each eigenfunction. -/
theorem canonical_heat_trace {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {a C : ℝ} (ha : 0 < a)
    (hbound : ∀ f, FormDom v f →
      a * (∑' n, (1 + ∑ j, ((n j : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) -
        C * (∫ x, ‖f x‖ ^ 2 ∂μcell) ≤ (form L v κ f f).re)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i => Real.exp (-(t * E.ε i))) := by
  let P : (Fin 3 → ℤ) → ℕ → ℝ := fun n i => ‖coeff (E.φ i) n‖ ^ 2
  let w : (Fin 3 → ℤ) → ℝ := fun n => 1 + ∑ j, (n j : ℝ)^2
  let f : (Fin 3 → ℤ) → ℝ := fun n => Real.exp (-(t*a*w n))
  have hP (n : Fin 3 → ℤ) (i : ℕ) : 0 ≤ P n i := sq_nonneg _
  have hrow (n : Fin 3 → ℤ) : HasSum (P n) 1 := eigenbasis_fourier_row E n
  have hcol (i : ℕ) : HasSum (fun n => P n i) 1 := by
    simpa only [MeasurableEigen.integral_orbital_norm_sq] using parseval (E.memL2 i)
  have hsf : Summable f := summable_exp_h1_weight (mul_pos ht ha)
  have hdouble := weighted_rows P hP hrow hsf
  have hmajor : Summable (fun i => Real.exp (t*C) * ∑' n, P n i * f n) :=
    hdouble.1.prod_symm.prod.mul_left _
  have hj (i : ℕ) : Real.exp (-(t*E.ε i)) ≤ Real.exp (t*C) * ∑' n, P n i * f n := by
    have henergy : Summable (fun n => P n i * w n) := by
      simpa only [P,w,mul_comm] using (E.eigen i).1.1.2
    have hjensen := (exp_neg_weighted_le (fun n => P n i) w (fun n => hP n i)
      (hcol i) (fun n => by dsimp [w]; positivity) henergy (mul_pos ht ha)).2
    have hc := hbound _ (E.eigen i).1
    rw [MeasurableEigen.integral_orbital_norm_sq] at hc
    have he := congrArg Complex.re ((E.eigen i).2 _ (E.eigen i).1)
    rw [E.orthonormal i i, ite_eq_left rfl, mul_one, Complex.ofReal_re] at he
    rw [he, mul_one] at hc
    have hl : a * (∑' n, P n i * w n) - C ≤ E.ε i := by
      simpa only [P,w,mul_comm] using hc
    calc
      _ ≤ Real.exp (t*C) * Real.exp (-(t*a * ∑' n, P n i * w n)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hj hmajor

end ThermalCrystals.Uniqueness
