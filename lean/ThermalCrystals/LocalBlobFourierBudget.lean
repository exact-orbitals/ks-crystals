import ThermalCrystals.BlobBudgetScales
import ThermalCrystals.BoxModeCounting

/-! # Finite Fourier window sizes for the overlapping local density blobs -/
noncomputable section
open Finset
namespace ThermalCrystals.BlobBudget

/-- The reciprocal mode counts share one global Bessel bound, independently
of which supports intersect. -/
def blobModeCount {n : ℕ} (A : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℕ := ⌈A*(∑ j, w j)/w i⌉₊

theorem blob_mode_allocation {n : ℕ} (A : ℝ) (hA : 1 ≤ A) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    let H := ∑ i, w i
    let m := blobModeCount A w
    (∀ i, 1 ≤ m i) ∧ (∑ i, (m i:ℝ)⁻¹) ≤ A⁻¹ ∧
      (∑ i, (1+(boxModeSide (m i):ℝ)^2) * (w i)^(5/3:ℝ)) ≤
        5*(A+1)^(2/3:ℝ)*H^(5/3:ℝ) := by
  intro H m
  have hApos : 0 < A := by linarith
  have wi i : w i ≤ H := single_le_sum (fun k _ => (hw k).le) (mem_univ i)
  have den i : 0 < H := (hw i).trans_le (wi i)
  have req i : A*H/w i ≤ (m i:ℝ) := Nat.le_ceil _
  have low i : 1 ≤ m i := by
    have h₁ : 1 ≤ A*H/w i := (one_le_div (hw i)).2
      ((wi i).trans (le_mul_of_one_le_left (den i).le hA))
    exact_mod_cast h₁.trans (req i)
  have up i : (m i:ℝ) ≤ (A+1)*H/w i := by
    have ceil : (m i:ℝ) ≤ A*H/w i + 1 := (Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg hApos.le (den i).le) (hw i).le)).le
    apply ceil.trans
    rw [add_mul,add_div,one_mul]
    exact add_le_add_right ((one_le_div (hw i)).2 (wi i)) _
  refine ⟨low,?_,?_⟩
  · by_cases hz : n=0
    · subst n; simpa using (inv_nonneg.mpr hApos.le)
    have hp := den (⟨0,Nat.pos_of_ne_zero hz⟩ : Fin n)
    calc
      _ ≤ ∑ i, w i/(A*H) := sum_le_sum fun i _ => by
        have pos : (0:ℝ) < m i := by exact_mod_cast Nat.zero_lt_of_lt (low i)
        rw [inv_eq_one_div,div_le_div_iff₀ pos (mul_pos hApos hp),one_mul,mul_comm (w i)]
        exact (div_le_iff₀ (hw i)).mp (req i)
      _ = A⁻¹ := by rw [← sum_div]; change H/(A*H)=A⁻¹; field_simp
  · have each (i) : (1+(boxModeSide (m i):ℝ)^2)*(w i)^(5/3:ℝ) ≤
        (5*(A+1)^(2/3:ℝ)*H^(2/3:ℝ))*w i := by
      have mpos : (1:ℝ) ≤ m i := by exact_mod_cast low i
      have ppos : (1:ℝ) ≤ (m i:ℝ)^(2/3:ℝ) := Real.one_le_rpow mpos (by norm_num)
      have side := boxModeSide_sq_le (m i)
      have b : 1+(boxModeSide (m i):ℝ)^2 ≤ 5*(m i:ℝ)^(2/3:ℝ) := by linarith
      have upper := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ m i) (up i) (by norm_num : 0 ≤ (2/3:ℝ))
      apply (mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_left upper (by norm_num)))
        (Real.rpow_nonneg (hw i).le _)).trans_eq
      rw [Real.div_rpow (mul_nonneg (by linarith) (den i).le) (hw i).le,
        Real.mul_rpow (by linarith : 0 ≤ A+1) (den i).le,
        show (5/3:ℝ)=2/3+1 by norm_num,Real.rpow_add_one (hw i).ne']
      field_simp [(Real.rpow_pos_of_pos (hw i) (2/3:ℝ)).ne']
    refine (sum_le_sum fun i _ => each i).trans_eq ?_
    rw [← mul_sum]
    change 5*(A+1)^(2/3:ℝ)*H^(2/3:ℝ)*H = 5*(A+1)^(2/3:ℝ)*H^(5/3:ℝ)
    have hH : 0 ≤ H := sum_nonneg fun i _ => (hw i).le
    rw [show (5/3:ℝ)=2/3+1 by norm_num,Real.rpow_add' hH (by norm_num : (2/3:ℝ)+1≠0),Real.rpow_one]
    ring

/-- On the actual gated widths, the count of modes needed for the Bessel
cap and their dimensionless kinetic cost both have volume-independent bounds. -/
theorem GatedRadii.fourier_window_budget {n : ℕ} {a : Fin n → ℝ} {r K B D c : ℝ}
    (h : GatedRadii a r K B D c) (A : ℝ) (hA : 1 ≤ A) :
    let p : ℝ := 6/5
    let H₀ := B+D*c^(1-p)/(1-(2:ℝ)^(1-p))
    let m := blobModeCount A (fun i => (a i)^(-p))
    (∀ i, 1 ≤ m i) ∧ (∑ i, (m i:ℝ)⁻¹) ≤ A⁻¹ ∧
      (∑ i, (1+(boxModeSide (m i):ℝ)^2)/(a i)^2) ≤
        5*(A+1)^(2/3:ℝ)*H₀^(5/3:ℝ)*(K/r)^2 := by
  intro p H₀ m
  let w := fun i => (a i)^(-p)
  have hw i : 0 < w i := Real.rpow_pos_of_pos (h.pos i) _
  obtain ⟨low,cap,budget⟩ := blob_mode_allocation A hA w hw
  refine ⟨low,cap,?_⟩
  have hk : 0 < K := by linarith [h.crowd_ge_four]
  have hs := div_pos hk h.radius_pos
  have Hb : (∑ i, w i) ≤ H₀*(K/r)^p := h.inverse_power_budget (p:=p) (by norm_num [p])
  have hH : 0 ≤ H₀ := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun i _ => (hw i).le).trans Hb) (Real.rpow_pos_of_pos hs p)
  have scale (i) : (w i)^(5/3:ℝ) = ((a i)^2)⁻¹ := by
    rw [show w i = (a i)^(-p) from rfl,← Real.rpow_mul (h.pos i).le,
      show (-p)*(5/3:ℝ) = -2 by norm_num [p],Real.rpow_neg (h.pos i).le,Real.rpow_two]
  simp_rw [scale] at budget
  simp only [div_eq_mul_inv]
  apply budget.trans
  have raised := Real.rpow_le_rpow (sum_nonneg fun i _ => (hw i).le) Hb (by norm_num : 0 ≤ (5/3:ℝ))
  rw [Real.mul_rpow hH (Real.rpow_nonneg hs.le _),← Real.rpow_mul hs.le,
    show p*(5/3:ℝ) = 2 by norm_num [p],Real.rpow_two] at raised
  exact (mul_le_mul_of_nonneg_left raised (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))).trans_eq (by ring)

end ThermalCrystals.BlobBudget
