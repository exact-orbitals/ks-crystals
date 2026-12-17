import ThermalCrystals.Uniqueness.KatoH1
import ThermalCrystals.ProbeFree

/-! # The Γ kinetic Poincaré inequality and the small-power recurrence -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal
namespace ThermalCrystals.BottomLower

/-- An explicit reciprocal lower bound for the first nonzero Γ kinetic frequency. -/
def groundPoincareConst (L : Lattice) : ℝ := frobSq L / (2 * Real.pi^2)

theorem groundPoincareConst_pos (L : Lattice) : 0 < groundPoincareConst L :=
  div_pos (frobSq_pos L) (by positivity)

theorem kinetic_gap (L : Lattice) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    1 ≤ groundPoincareConst L * L.kin 0 n := by
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let u := fun j => (n j:ℝ)
  let w := (Matrix.transpose L.A⁻¹).mulVec u
  have hu : u = (Matrix.transpose L.A).mulVec w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit,
      Matrix.transpose_one, Matrix.one_mulVec]
  have he : u i = ∑ j, L.A j i * w j := by
    conv_lhs => rw [hu]
    simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => L.A j i) w
  rw [← he] at hsq
  have hrow : (∑ j, (L.A j i)^2) ≤ frobSq L :=
    Finset.single_le_sum (f := fun i => ∑ j, (L.A j i)^2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h1 : 1 ≤ (u i)^2 := by
    apply (one_le_sq_iff_one_le_abs _).mpr
    change 1 ≤ |(n i : ℝ)|
    exact_mod_cast Int.one_le_abs hi
  have hkin : L.kin 0 n = 2*Real.pi^2*(∑ j, (w j)^2) := by
    have hvec : (fun j => (n j:ℝ)+(0 : Fin 3 → ℝ) j) = u := by ext; simp [u]
    unfold Lattice.kin Lattice.momentum
    rw [hvec]
    have hm (j : Fin 3) : (((2*Real.pi) • w) j)^2 = 4*Real.pi^2*(w j)^2 := by
      simp only [Pi.smul_apply,smul_eq_mul]; ring
    change (1/2:ℝ)*(∑ j, (((2*Real.pi) • w) j)^2) = _
    simp_rw [hm,← Finset.mul_sum]
    ring
  rw [hkin]
  calc
    1 ≤ frobSq L * ∑ j, (w j)^2 :=
      (h1.trans hsq).trans (mul_le_mul_of_nonneg_right hrow (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by unfold groundPoincareConst; field_simp

/-- Parseval gives the variance exactly after removing the zero character.
The multiplier on every remaining character is bounded by the Γ kinetic form. -/
theorem ground_gamma_poincare (L : Lattice) {w : Cell → ℝ}
    (hw : MemH1 fun x => (w x:ℂ)) :
    (∫ x, (w x)^2 ∂μcell) - (∫ x, w x ∂μcell)^2 ≤
      groundPoincareConst L * (kinForm L 0 (fun x => (w x:ℂ)) (fun x => (w x:ℂ))).re := by
  let f := fun x => (w x:ℂ)
  have hp : HasSum (fun n => ‖coeff f n‖^2) (∫ x, w x^2 ∂μcell) := by
    simpa only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs] using parseval hw.1
  have hkin := (Uniqueness.hasSum_kinetic_norm_sq L 0 hw).mul_left (groundPoincareConst L)
  have hzero : ‖coeff f 0‖^2 = (∫ x, w x ∂μcell)^2 := by
    simp [coeff, f, UnitAddTorus.mFourier_zero, integral_complex_ofReal, Real.norm_eq_abs]
  have h₀ := hasSum_ite_eq (0 : Fin 3 → ℤ) (‖coeff f 0‖^2)
  have h := hp.sub h₀
  rw [← hzero, ← h.tsum_eq, ← hkin.tsum_eq]
  apply h.summable.tsum_le_tsum _ hkin.summable
  intro n
  by_cases hn : n=0
  · subst n
    simpa using (mul_nonneg (groundPoincareConst_pos L).le
      (mul_nonneg (kin_nonneg L 0 (0 : Fin 3 → ℤ)) (sq_nonneg ‖coeff f 0‖)))
  · simp only [hn, ↓reduceIte, sub_zero]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (kinetic_gap L hn)

/-- The multiplicative variance recurrence, with one constant for both signs
of the exponent. The power belongs to the genuine Fourier H¹ domain. -/
theorem ground_small_power_recurrence (L : Lattice) (z : Cell → ℝ)
    (hz : ∀ᵐ x ∂μcell, 0 ≤ z x) (s K : ℝ)
    (hw : MemH1 fun x => ((z x ^ (s/2) : ℝ) : ℂ))
    (hT : (kinForm L 0 (fun x => ((z x ^ (s/2) : ℝ) : ℂ)) (fun x => ((z x ^ (s/2) : ℝ) : ℂ))).re ≤
      K*s^2*(∫ x, z x^s ∂μcell)) :
    (1 - (groundPoincareConst L * K)*s^2)*(∫ x, z x^s ∂μcell) ≤
      (∫ x, z x^(s/2) ∂μcell)^2 := by
  have hh := ground_gamma_poincare L hw
  have he : (∫ x, (z x^(s/2))^2 ∂μcell) = ∫ x, z x^s ∂μcell := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [he] at hh
  have ht := mul_le_mul_of_nonneg_left hT (groundPoincareConst_pos L).le
  linarith only [hh, ht]

end ThermalCrystals.BottomLower
