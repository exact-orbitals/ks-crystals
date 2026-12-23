module

public import ThermalCrystals.Ground.ShellSelection

/-! # The localization error of the cutoffs of empty shells -/

@[expose] public noncomputable section
open Finset
open ThermalCrystals.Interacting.TaggedHessian
namespace ThermalCrystals.Ground.ShellSelection

/-- The derivative of the product of the `h u` in the coordinate `a` of particle `l`. -/
def productD {n : ℕ} (h : Fin n → ℝ) (dh : Fin n → Fin 3 → ℝ) (l : Fin n) (a : Fin 3) : ℝ :=
  dh l a * ∏ u ∈ Finset.univ.erase l, h u

/-- The derivative of `raw` in the coordinate `a` of particle `l`. -/
def rawD {n : ℕ} (k : ℝ) (h : Index n → Fin n → ℝ) (dk : Fin n → Fin 3 → ℝ)
    (dh : Index n → Fin n → Fin 3 → ℝ) (α : Index n) (l : Fin n) (a : Fin 3) : ℝ :=
  ((deriv (shellCutoff α.1.val) k * ∏ u, h α u) * dk l a +
    shellCutoff α.1.val k * productD (h α) (dh α) l a) / Real.sqrt (shellCount α.1.val)

/-- If the squared gradient of each factor is at most `E (1 - h²)`, then the squared gradient of the
product is at most `E`, for any number of particles. -/
theorem productD_energy {n : ℕ} (h : Fin n → ℝ) (dh : Fin n → Fin 3 → ℝ)
    (box : ∀ l, 0 ≤ h l ∧ h l ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (de : ∀ l, ∑ a, dh l a ^ 2 ≤ E*(1-h l^2)) :
    ∑ l, ∑ a, productD h dh l a ^ 2 ≤ E := by
  let u (l : Fin n) := h l ^ 2
  have hu (l) : 0 ≤ u l ∧ u l ≤ 1 := ⟨sq_nonneg _,pow_le_one₀ (box l).1 (box l).2⟩
  let P (l : Fin n) : ℝ := ∏ j ∈ Finset.univ.erase l, u j
  have p0 (l : Fin n) : 0 ≤ P l := Finset.prod_nonneg (fun j _ => (hu j).1)
  calc
    _ = ∑ l, (∑ a, dh l a ^2)*P l := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [productD,mul_pow,←Finset.prod_pow,←Finset.sum_mul,P,u]
    _ ≤ ∑ l, E * ((1-u l)*P l) := Finset.sum_le_sum fun l _ => by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (de l) (p0 l)
    _ ≤ E := by
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (single_failure_sum_le Finset.univ u hu) hE).trans_eq (mul_one _)

/-- A two-term product rule in Euclidean coordinates. -/
private theorem linear_energy {n : ℕ} {J : ℝ} (hJ : 0 < J) (x y : ℝ)
    (e f : Fin n → Fin 3 → ℝ) :
    (∑ l, ∑ a, ((x*e l a+y*f l a)/Real.sqrt J)^2) ≤
      2/J * (x^2*(∑ l, ∑ a, e l a^2) + y^2*(∑ l, ∑ a, f l a^2)) := by
  calc
    _ ≤ ∑ l, ∑ a, 2/J * (x^2 * e l a^2 + y^2 * f l a^2) := by
      gcongr with l hl a ha
      rw [div_pow,Real.sq_sqrt hJ.le]
      have positive := sq_nonneg (x*e l a-y*f l a)
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hJ]
      nlinarith only [positive]
    _ = _ := by simp_rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]

private theorem level_energy {n : ℕ} (k : ℝ) (h : Index n → Fin n → ℝ)
    (dk : Fin n → Fin 3 → ℝ) (dh : Index n → Fin n → Fin 3 → ℝ)
    (box : ∀ α l, 0 ≤ h α l ∧ h α l ≤ 1) {U D : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D)
    (ud : ∑ l, ∑ a, dk l a^2 ≤ U)
    (hd : ∀ α l, ∑ a, dh α l a^2 ≤ D*(shellCount α.1.val:ℝ)^2*(1-h α l^2))
    (j : Window n) :
    (∑ i : Fin (shellCount j.val), ∑ l, ∑ a, rawD k h dk dh ⟨j,i⟩ l a ^2) ≤
      2 * ((deriv (shellCutoff j.val) k)^2*U + (shellCutoff j.val k)^2*(D*(shellCount j.val:ℝ)^2)) := by
  let J : ℝ := shellCount j.val
  have hJ : 0 < J := by dsimp [J]; exact_mod_cast shellCount_pos j.val
  let g := shellCutoff j.val k
  let dg := deriv (shellCutoff j.val) k
  let E := dg^2*U + g^2*(D*J^2)
  have each (i : Fin (shellCount j.val)) :
      ∑ l, ∑ a, rawD k h dk dh ⟨j,i⟩ l a ^2 ≤ (2/J)*E := by
    let α : Index n := ⟨j,i⟩
    let p := ∏ u, h α u
    have p0 : 0 ≤ p := Finset.prod_nonneg fun u _ => (box α u).1
    have p1 : p ≤ 1 := Finset.prod_le_one₀ (fun l _ => (box α l).1) (fun l _ => (box α l).2)
    have pe := productD_energy (h α) (dh α) (box α) (mul_nonneg hD (sq_nonneg J)) (hd α)
    apply (linear_energy hJ (dg*p) g dk (productD (h α) (dh α))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add _ (mul_le_mul_of_nonneg_left pe (sq_nonneg g))
    rw [mul_pow]
    have p2 := pow_le_one₀ p0 p1 (n:=2)
    calc
      _ ≤ (dg ^ 2 * p^2) * U :=
        mul_le_mul_of_nonneg_left ud (mul_nonneg (sq_nonneg dg) (sq_nonneg p))
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right p2 hU).trans_eq (one_mul U)) (sq_nonneg dg)
  apply (Finset.sum_le_sum (fun i _ => each i)).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change J*(2/J*E) ≤ 2*E
  exact le_of_eq (by field_simp)

/-- Exchange of the sum over the windows and intervals with the sum over the coordinates. -/
private theorem sum_switch {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → Fin n → Fin 3 → ℝ) :
    ∑ i, ∑ l, ∑ a, f i l a = ∑ l, ∑ a, ∑ i, f i l a := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- The bound for the squared gradients of the cutoffs before normalization. -/
theorem raw_ims_bound :
    ∃ C ≥ (0 : ℝ), ∀ {n : ℕ} {k : ℝ}, 0 ≤ k →
      ∀ (h : Index n → Fin n → ℝ) (dk : Fin n → Fin 3 → ℝ) (dh : Index n → Fin n → Fin 3 → ℝ),
      (∀ α l, 0 ≤ h α l ∧ h α l ≤ 1) → ∀ {U D : ℝ}, 0 ≤ U → 0 ≤ D →
      (∑ l, ∑ a, dk l a^2 ≤ U) →
      (∀ α l, ∑ a, dh α l a^2 ≤ D*(shellCount α.1.val:ℝ)^2*(1-h α l^2)) →
      (∑ α, ∑ l, ∑ a, rawD k h dk dh α l a^2) ≤ C*(U + D*(1+k)^2) := by
  classical
  obtain ⟨B,hB,der⟩ := shellCutoff_derivatives
  refine ⟨10*(B^2+256), by positivity, ?_⟩
  intro n k hk h dk dh box U D hU hD ud hd
  let E := B^2*U + 256*(D*(1+k)^2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have level (j : Window n) : (∑ i : Fin (shellCount j.val), ∑ l, ∑ a,
      rawD k h dk dh ⟨j,i⟩ l a^2) ≤ 2*E*(if padded j.val k then 1 else 0) := by
    apply (level_energy k h dk dh box hU hD ud hd j).trans
    have dd := (der j.val k).1
    by_cases pad : padded j.val k
    · simp only [ite_eq_left pad,mul_one] at dd ⊢
      have bnd : |deriv (shellCutoff j.val) k| ≤ B := dd.trans
        (div_le_self hB (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
      have d2 : (deriv (shellCutoff j.val) k)^2 ≤ B^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bnd 2
      have g2 := pow_le_one₀ (shellProfile_range ((1+k)/2^j.val)).1
        (shellProfile_range ((1+k)/2^j.val)).2 (n:=2)
      have jj : (shellCount j.val:ℝ) ≤ 16*(1+k) := by
        simp only [shellCount,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
        linarith [pad.1]
      have js : (shellCount j.val:ℝ)^2 ≤ 256*(1+k)^2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) jj 2
        nlinarith only [this]
      have term : shellCutoff j.val k ^2*(D*(shellCount j.val:ℝ)^2) ≤ 256*(D*(1+k)^2) := by
        calc
          _ ≤ 1*(D*(shellCount j.val:ℝ)^2) := mul_le_mul_of_nonneg_right g2
            (mul_nonneg hD (sq_nonneg _))
          _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left js hD]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right d2 hU) term) (by norm_num)
    · rw [ite_eq_right pad] at dd ⊢
      have dz : deriv (shellCutoff j.val) k = 0 := abs_nonpos_iff.mp dd
      simp [shellCutoff_off pad,dz]
  have ov : (∑ j : Window n, (if padded j.val k then (1:ℝ) else 0)) ≤ 5 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if padded j k then (1:ℝ) else 0)]
    exact padded_sum_le hk _
  rw [Fintype.sum_sigma]
  apply (Finset.sum_le_sum fun j _ => level j).trans
  rw [←Finset.mul_sum]
  have ov' := mul_le_mul_of_nonneg_left ov (mul_nonneg (by norm_num : (0:ℝ)≤2) hE)
  dsimp only [E] at ov'
  nlinarith only [ov',mul_nonneg (sq_nonneg B) (mul_nonneg hD (sq_nonneg (1+k))),hU]

/-- **The localization error.** The sum of the squared gradients of the normalized cutoffs is at
most `C (U + D (1 + k)²)`, where `U` bounds the squared gradient of the local count `k`, and the
squared gradient of a factor at a level with `J` intervals is at most `D J² (1 - h²)`. -/
theorem normalized_ims_bound :
    ∃ C ≥ (0 : ℝ), ∀ {n : ℕ} {k : ℝ}, 0 ≤ k → k ≤ n →
      ∀ (h : Index n → Fin n → ℝ) (dk : Fin n → Fin 3 → ℝ) (dh : Index n → Fin n → Fin 3 → ℝ),
      (∀ α l, 0 ≤ h α l ∧ h α l ≤ 1) →
      (∀ j : Window n, (∑ l, ∑ i : Fin (shellCount j.val), (1-h ⟨j,i⟩ l ^2)) ≤ k) →
      ∀ {U D : ℝ}, 0 ≤ U → 0 ≤ D → (∑ l, ∑ a, dk l a^2 ≤ U) →
      (∀ α l, ∑ a, dh α l a^2 ≤ D*(shellCount α.1.val:ℝ)^2*(1-h α l^2)) →
      (∑ α, ∑ l, ∑ a, normalizedD (raw k h) (fun β => rawD k h dk dh β l a) α ^2)
        ≤ C*(U + D*(1+k)^2) := by
  obtain ⟨C,hC,est⟩ := raw_ims_bound
  refine ⟨2*C,by positivity,?_⟩
  intro n k hk kn h dk dh box spoils U D hU hD ud hd
  have mass := raw_mass_lower hk kn h box spoils
  have pos : 0 < ∑ α, raw k h α^2 := by linarith
  have each (l : Fin n) (a : Fin 3) : (∑ α, normalizedD (raw k h) (fun β => rawD k h dk dh β l a) α ^2)
      ≤ 2*(∑ α, rawD k h dk dh α l a ^2) := by
    apply (normalizedD_sq_sum _ _ pos).trans
    apply (div_le_iff₀ pos).2
    have nonneg : 0 ≤ ∑ α, rawD k h dk dh α l a ^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left mass nonneg]
  rw [sum_switch]
  apply (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => each l a).trans
  simp_rw [←Finset.mul_sum]
  rw [←sum_switch]
  exact (mul_le_mul_of_nonneg_left (est hk h dk dh box hU hD ud hd) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end ThermalCrystals.Ground.ShellSelection
