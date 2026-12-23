module

public import ThermalCrystals.TaggedHessianWindows

/-!
# Selection of an empty radial shell

The local count `k` lies in some dyadic window. For the window at the scale `2^j` there are
`8 · 2^j` disjoint intervals of radii. Each particle lies in at most one of them, so at least half
of the intervals are empty. Hence the sum of the squared products `raw` is bounded below, and the
family can be divided by the root of this sum (`normalized`). -/

@[expose] public noncomputable section

open Finset
open ThermalCrystals.Interacting.TaggedHessian
namespace ThermalCrystals.Ground.ShellSelection

/-- The dyadic windows for the count of at most `n` particles. -/
abbrev Window (n : ℕ) := Fin (Nat.log 2 (2*n+2)+1)

/-- The number of intervals at the level `j`. -/
def shellCount (j : ℕ) : ℕ := 8 * 2^j

/-- A window together with one of its intervals. -/
abbrev Index (n : ℕ) := (j : Window n) × Fin (shellCount j.val)

theorem shellCount_pos (j : ℕ) : 0 < shellCount j := by unfold shellCount; positivity

/-- The cutoff of one interval before normalization, with one factor `h α l` for each particle `l`.
-/
def raw {n : ℕ} (k : ℝ) (h : Index n → Fin n → ℝ) (α : Index n) : ℝ :=
  shellCutoff α.1.val k * (∏ l, h α l) / Real.sqrt (shellCount α.1.val)

/-- A vector divided by its Euclidean norm. -/
def normalized {ι : Type*} [Fintype ι] (t : ι → ℝ) (α : ι) : ℝ :=
  t α / Real.sqrt (∑ β, t β ^ 2)

/-- The derivative of `normalized` at `t` in the direction `dt`. -/
def normalizedD {ι : Type*} [Fintype ι] (t dt : ι → ℝ) (α : ι) : ℝ :=
  (dt α - t α * (∑ β, t β * dt β) / (∑ β, t β ^ 2)) / Real.sqrt (∑ β, t β ^ 2)

/-- The cutoff of an interval vanishes when the factor of one particle vanishes. -/
theorem normalized_raw_zero {n : ℕ} (k : ℝ) (h : Index n → Fin n → ℝ) (α : Index n)
    {l : Fin n} (hz : h α l = 0) : normalized (raw k h) α = 0 := by
  classical
  simp [normalized,raw,Finset.prod_eq_zero (Finset.mem_univ l) hz]

/-- Where the cutoff does not vanish, the number of intervals is at most `16 (1 + k)`. -/
theorem active_width {n : ℕ} (k : ℝ) (h : Index n → Fin n → ℝ) {α : Index n}
    (ha : normalized (raw k h) α ≠ 0) : (shellCount α.1.val : ℝ) ≤ 16*(1+k) := by
  have hp : padded α.1.val k := by
    by_contra hoff
    exact ha (by simp [normalized,raw,shellCutoff_off hoff])
  simp only [shellCount,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith [hp.1]

theorem normalized_sq_sum {ι : Type*} [Fintype ι] (t : ι → ℝ) (hp : 0 < ∑ β, t β ^ 2) :
    ∑ α, normalized t α ^ 2 = 1 := by
  simp only [normalized,div_pow,Real.sq_sqrt hp.le,← Finset.sum_div,div_self hp.ne']

/-- The derivative of a normalized vector is at most the derivative of the vector divided by its
norm. -/
theorem normalizedD_sq_sum {ι : Type*} [Fintype ι] (t dt : ι → ℝ) (hp : 0 < ∑ β, t β ^ 2) :
    ∑ α, normalizedD t dt α ^ 2 ≤ (∑ α, dt α ^ 2) / (∑ β, t β ^ 2) := by
  let b := ∑ β, t β^2
  let d := ∑ β, t β * dt β
  have bpos : 0 < b := hp
  have expand (α : ι) : (dt α - t α*d/b)^2 =
      dt α^2 - (2*d/b)*(t α*dt α) + (d/b)^2*t α^2 := by ring
  simp only [normalizedD,div_pow,Real.sq_sqrt hp.le,←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hp.le
  change ∑ α, (dt α-t α*d/b)^2 ≤ _
  simp_rw [expand]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  change (∑ α, dt α ^ 2) - (2*d/b)*d + (d/b)^2*b ≤ _
  have e : (d/b)^2*b = d^2/b := by field_simp
  rw [e]
  have good := div_nonneg (sq_nonneg d) bpos.le
  linarith [show 2*d/b*d = 2*(d^2/b) by ring]

/-- For numbers in `[0, 1]`, one minus the product is at most the sum of the `1 - u l`. -/
theorem one_sub_product_le {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ l, 0 ≤ u l ∧ u l ≤ 1) :
    1 - ∏ l ∈ s, u l ≤ ∑ l ∈ s, (1-u l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hprod := Finset.prod_le_one₀ (s:=s) (fun l _ => (hu l).1) (fun l _ => (hu l).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hu i).2) (sub_nonneg.mpr hprod)]

/-- For numbers in `[0, 1]`, the sum over `l` of `1 - u l` times the product of the other numbers is
at most one, for any number of factors. -/
theorem single_failure_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ l, 0 ≤ u l ∧ u l ≤ 1) :
    ∑ l ∈ s, (1-u l)*(∏ p ∈ s.erase l, u p) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.erase_insert hi]
    have eq : ∑ l ∈ s, (1-u l)*(∏ p ∈ (insert i s).erase l, u p) =
        u i * ∑ l ∈ s, (1-u l)*(∏ p ∈ s.erase l, u p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      have hn : l ≠ i := by rintro rfl; exact hi hl
      rw [Finset.erase_insert_of_ne hn.symm,Finset.prod_insert (by simp [hi])]
      ring
    rw [eq]
    have hp := Finset.prod_le_one₀ (s:=s) (fun l _ => (hu l).1) (fun l _ => (hu l).2)
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (hu i).2),
      mul_le_mul_of_nonneg_left ih (hu i).1]

/-- The sum of the squared cutoffs before normalization is at least `1 / 2`, since each particle
lies in at most one interval of a window. -/
theorem raw_mass_lower {n : ℕ} {k : ℝ} (hk : 0 ≤ k) (hn : k ≤ n) (h : Index n → Fin n → ℝ)
    (hbox : ∀ α l, 0 ≤ h α l ∧ h α l ≤ 1)
    (spoiled : ∀ j : Window n, (∑ l, ∑ i : Fin (shellCount j.val), (1-h ⟨j,i⟩ l ^2)) ≤ k) :
    1/2 ≤ ∑ α, raw k h α ^ 2 := by
  classical
  obtain ⟨j0,h1⟩ := shellCutoff_covers hk
  have pad : padded j0 k := by by_contra h'; rw [shellCutoff_off h'] at h1; norm_num at h1
  have js : (2:ℝ)^j0 ≤ (2*n+2:ℕ) := by push_cast; linarith [pad.1]
  have jNat : 2^j0 ≤ 2*n+2 := by exact_mod_cast js
  let j : Window n := ⟨j0, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) jNat)⟩
  let J := shellCount j.val
  have Jpos : 0 < (J:ℝ) := by exact_mod_cast shellCount_pos j.val
  have Jsize : k ≤ (J:ℝ)/2 := by
    change k ≤ (shellCount j0 : ℝ)/2
    simp only [shellCount,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    linarith [pad.2]
  have hs (i : Fin J) :
      1 - (∏ l, h ⟨j,i⟩ l)^2 ≤ ∑ l, (1 - h ⟨j,i⟩ l ^2) := by
    rw [←Finset.prod_pow]
    exact one_sub_product_le _ _ (fun l => ⟨sq_nonneg _, pow_le_one₀ (hbox _ l).1 (hbox _ l).2⟩)
  have pp : J - (∑ i : Fin J, (∏ l, h ⟨j,i⟩ l)^2) ≤ k := by
    calc
      _ = ∑ i : Fin J, (1-(∏ l, h ⟨j,i⟩ l)^2) := by simp [Finset.sum_sub_distrib]
      _ ≤ _ := (Finset.sum_le_sum (fun i _ => hs i)).trans ((Finset.sum_comm ..).le.trans (spoiled j))
  have each (i : Fin J) : raw k h ⟨j,i⟩^2 = (∏ l, h ⟨j,i⟩ l)^2/(J:ℝ) := by
    simp only [raw, show shellCutoff j.val k = 1 from h1,one_mul,div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl
  rw [Fintype.sum_sigma]
  apply le_trans _ (Finset.single_le_sum (f:=fun j' : Window n =>
    ∑ i : Fin (shellCount j'.val), raw k h ⟨j',i⟩^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  simp_rw [each]
  rw [←Finset.sum_div,le_div_iff₀ Jpos]
  linarith

end ThermalCrystals.Ground.ShellSelection
