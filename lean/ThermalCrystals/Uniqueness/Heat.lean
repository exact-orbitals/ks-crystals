import ThermalCrystals.Uniqueness.Coercivity
import ThermalCrystals.Uniqueness.Kernel
import ThermalCrystals.Uniqueness.Overlap
import ThermalCrystals.Uniqueness.SpectralEnergy
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Countable Jensen inequality for the exponential, proved by summing its
supporting tangent. Both weighted series are genuinely summable. -/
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

/-- Summability of the Gaussian of the exact canonical H1 weight. -/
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
  rw [← inner2_eq_coeff n (E.φ i), ← raw_inner_toLp (memH1_mFourier n).1 hi,
    norm_inner_symm, raw_inner_toLp hi (memH1_mFourier n).1]

/-- An arbitrary, unordered complete weak eigenbasis of a coercive canonical
form has a genuinely summable heat trace. The proof sums exponential Jensen
against its doubly stochastic Fourier overlaps; no eigenvalue ordering or
measurable spectral selection is required. -/
theorem canonical_heat_trace {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {a C : ℝ} (ha : 0 < a)
    (hbound : ∀ f, FormDom v f →
      a * (∑' n, (1 + ∑ j, ((n j : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) -
        C * (∫ x, ‖f x‖ ^ 2 ∂μcell) ≤ (form L v κ f f).re)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i => Real.exp (-(t * E.ε i))) ∧
    (∑' i, Real.exp (-(t * E.ε i))) ≤ Real.exp (t*C) *
      ∑' n : Fin 3 → ℤ, Real.exp (-(t*a*(1 + ∑ j, (n j : ℝ)^2))) := by
  let P : (Fin 3 → ℤ) → ℕ → ℝ := fun n i => ‖coeff (E.φ i) n‖ ^ 2
  let w : (Fin 3 → ℤ) → ℝ := fun n => 1 + ∑ j, (n j : ℝ)^2
  let f : (Fin 3 → ℤ) → ℝ := fun n => Real.exp (-(t*a*w n))
  have hP (n : Fin 3 → ℤ) (i : ℕ) : 0 ≤ P n i := sq_nonneg _
  have hrow (n : Fin 3 → ℤ) : HasSum (P n) 1 := eigenbasis_fourier_row E n
  have hcol (i : ℕ) : HasSum (fun n => P n i) 1 := by
    simpa only [eigenbasis_integral_norm_sq] using parseval (E.memL2 i)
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
    rw [eigenbasis_integral_norm_sq] at hc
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
  have hsum : Summable (fun i => Real.exp (-(t*E.ε i))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hj hmajor
  refine ⟨hsum, (hsum.tsum_le_tsum hj hmajor).trans_eq ?_⟩
  rw [tsum_mul_left]
  congr 1
  have hh : (∑' i, ∑' n, P n i * f n) = ∑' p : ℕ × (Fin 3 → ℤ), P p.2 p.1 * f p.2 := by
    exact (hdouble.1.prod_symm.tsum_prod' (fun i => hdouble.1.prod_symm.prod_factor i)).symm
  rw [hh]
  exact ((Equiv.prodComm ℕ (Fin 3 → ℤ)).tsum_eq
    (fun p : (Fin 3 → ℤ) × ℕ => P p.1 p.2 * f p.1)).trans hdouble.2

/-- Uniform Gaussian heat-trace bound for the exact Kato class. No bound is
claimed on tails of arbitrary eigenbasis indices. -/
theorem kato_uniform_heat_trace (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    {v : Cell → ℝ} (hv : ThermalCrystals.Kato L v) :
    ∃ a > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ E : Eigenbasis L v κ,
      ∀ t > (0 : ℝ), Summable (fun i => Real.exp (-(t * E.ε i))) ∧
        (∑' i, Real.exp (-(t * E.ε i))) ≤ Real.exp (t*C) *
          ∑' n : Fin 3 → ℤ, Real.exp (-(t*a*(1 + ∑ j, (n j : ℝ)^2))) := by
  obtain ⟨a,ha,C,hC,hb⟩ := kato_uniform_h1_coercivity L hInput hv
  exact ⟨a,ha,C,hC,fun κ hκ E t ht => canonical_heat_trace E ha
    (fun f hf => hb κ hκ f hf.1) ht⟩

/-- The same uniform semibound applies to every eigenvalue of every unordered
canonical weak eigenbasis. -/
theorem kato_uniform_eigenvalue_lower (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    {v : Cell → ℝ} (hv : ThermalCrystals.Kato L v) :
    ∃ C ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ E : Eigenbasis L v κ, ∀ i, -C ≤ E.ε i := by
  obtain ⟨C,hC,hb⟩ := kato_uniform_semibounded L hInput hv
  refine ⟨C,hC,fun κ hκ E i => ?_⟩
  have hh := hb κ hκ _ (E.eigen i).1
  rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i,
    ite_eq_left rfl, mul_one, Complex.ofReal_re, Complex.one_re, mul_one] at hh
  exact hh
end ThermalCrystals.Uniqueness
