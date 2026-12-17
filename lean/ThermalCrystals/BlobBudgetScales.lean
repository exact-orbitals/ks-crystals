import ThermalCrystals.Defs

/-!
# Dyadic radius budgets for a gated list of blobs

The scale count and lower gap are geometric hypotheses. Radii in the count are divided by
the physical reference radius `r`.
-/

open Finset

noncomputable section

namespace ThermalCrystals.BlobBudget

/-- Gated radii with total count at most `B * K`, gap at least `c * r / K`, and at
most `D * K * d` tags in a dyadic shell starting at the normalized radius `d`. -/
structure GatedRadii {n : ℕ} (a : Fin n → ℝ) (r K B D c : ℝ) : Prop where
  radius_pos : 0 < r
  crowd_ge_four : 4 ≤ K
  cap_nonneg : 0 ≤ B
  shell_nonneg : 0 ≤ D
  gap_factor_pos : 0 < c
  gap_factor_le_one : c ≤ 1
  count_le : (n : ℝ) ≤ B * K
  gap : ∀ i, c / K ≤ a i / r
  shell : ∀ j : ℕ, (c / K) * 2 ^ j ≤ 1 →
    ((univ.filter fun i => (c / K) * 2 ^ j ≤ a i / r ∧ a i / r < (c / K) * 2 ^ (j + 1)).card : ℝ)
      ≤ D * K * ((c / K) * 2 ^ j)

variable {n : ℕ} {a : Fin n → ℝ} {r K B D c : ℝ}

private theorem GatedRadii.crowd_pos (h : GatedRadii a r K B D c) : 0 < K := by
  linarith [h.crowd_ge_four]

/-- Every radius in a gated list is positive. -/
theorem GatedRadii.pos (h : GatedRadii a r K B D c) (i : Fin n) : 0 < a i := by
  have hc : 0 < c / K := div_pos h.gap_factor_pos h.crowd_pos
  exact (div_pos_iff_of_pos_right h.radius_pos).mp (hc.trans_le (h.gap i))

private theorem exists_scale (b s : ℝ) (J : ℕ) (hb : b ≤ s) (hs : s < b * 2 ^ J) :
    ∃ j < J, b * 2 ^ j ≤ s ∧ s < b * 2 ^ (j + 1) := by
  induction J with
  | zero => simp at hs; exact (not_lt_of_ge hb hs).elim
  | succ J ih =>
    by_cases hj : s < b * 2 ^ J
    · obtain ⟨j, hjJ, hl, hu⟩ := ih hj
      exact ⟨j, hjJ.trans (Nat.lt_succ_self J), hl, hu⟩
    · exact ⟨J, Nat.lt_succ_self J, le_of_not_gt hj, hs⟩

private theorem GatedRadii.normalized_moment_le (h : GatedRadii a r K B D c) {p : ℝ}
    (hp : 0 ≤ p) :
    (∑ i, (a i / r) ^ (-p)) ≤ B * K + D * K *
      (c / K) ^ (1 - p) * ∑ j ∈ range ⌈Real.log (K / c) / Real.log 2⌉₊, ((2 : ℝ) ^ (1 - p)) ^ j := by
  let b := c / K
  let q := Real.log (K / c) / Real.log 2
  let J := ⌈q⌉₊
  let s : Fin n → ℝ := fun i => a i / r
  let d : ℕ → ℝ := fun j => b * 2 ^ j
  let shell : ℕ → Finset (Fin n) := fun j => univ.filter fun i => d j ≤ s i ∧ s i < d (j + 1)
  have hb : 0 < b := div_pos h.gap_factor_pos h.crowd_pos
  have hs (i : Fin n) : 0 < s i := hb.trans_le (h.gap i)
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hKc : 0 < K / c := div_pos h.crowd_pos h.gap_factor_pos
  have hq : (2 : ℝ) ^ q = K / c := by
    rw [Real.rpow_def_of_pos (by norm_num), show Real.log 2 * q = Real.log (K / c) by
      dsimp [q]; field_simp]
    exact Real.exp_log hKc
  have hbq : b * (2 : ℝ) ^ q = 1 := by
    rw [hq]
    dsimp [b]
    field_simp [h.gap_factor_pos.ne', h.crowd_pos.ne']
  have hJ : 1 ≤ d J := by
    rw [← hbq]
    change b * (2 : ℝ) ^ q ≤ b * 2 ^ J
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 (Nat.le_ceil q)) hb.le
  have hj (j : ℕ) (hjJ : j ∈ range J) : d j ≤ 1 := by
    rw [← hbq]
    change b * 2 ^ j ≤ b * (2 : ℝ) ^ q
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
        ((Nat.lt_ceil.mp (mem_range.mp hjJ)).le)) hb.le
  have hsmall (i : Fin n) (hi : s i < 1) :
      s i ^ (-p) ≤ ∑ j ∈ range J, if i ∈ shell j then s i ^ (-p) else 0 := by
    obtain ⟨j, hjJ, hl, hu⟩ := exists_scale b (s i) J (h.gap i) (hi.trans_le hJ)
    have hij : i ∈ shell j := mem_filter.mpr ⟨mem_univ _, hl, hu⟩
    have hsingle := single_le_sum (f := fun k => if i ∈ shell k then s i ^ (-p) else 0)
      (fun k _ => by
        split
        · exact Real.rpow_nonneg (hs i).le _
        · exact le_rfl) (mem_range.mpr hjJ)
    simpa only [ite_eq_left hij] using hsingle
  have hcut (i : Fin n) : s i ^ (-p) ≤
      (if 1 ≤ s i then 1 else 0) + ∑ j ∈ range J, if i ∈ shell j then s i ^ (-p) else 0 := by
    by_cases hi : 1 ≤ s i
    · have hc : s i ^ (-p) ≤ 1 := by
        rw [← Real.one_rpow (-p)]
        exact Real.rpow_le_rpow_of_nonpos zero_lt_one hi (neg_nonpos.mpr hp)
      rw [ite_eq_left hi]
      exact hc.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => by split <;> positivity))
    · rw [ite_eq_right hi, zero_add]
      exact hsmall i (lt_of_not_ge hi)
  have hshell (j : ℕ) (hjJ : j ∈ range J) :
      (∑ i ∈ shell j, s i ^ (-p)) ≤ D * K * b ^ (1 - p) * ((2 : ℝ) ^ (1 - p)) ^ j := by
    have hcard : ((shell j).card : ℝ) ≤ D * K * d j := h.shell j (hj j hjJ)
    calc
      (∑ i ∈ shell j, s i ^ (-p)) ≤ ∑ _i ∈ shell j, d j ^ (-p) :=
        sum_le_sum fun i hi => Real.rpow_le_rpow_of_nonpos (hd j) (mem_filter.mp hi).2.1
          (neg_nonpos.mpr hp)
      _ = (shell j).card * d j ^ (-p) := by simp
      _ ≤ (D * K * d j) * d j ^ (-p) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = D * K * b ^ (1 - p) * ((2 : ℝ) ^ (1 - p)) ^ j := by
        have hmul : d j * d j ^ (-p) = d j ^ (1 - p) := by
          nth_rw 1 [← Real.rpow_one (d j)]
          rw [← Real.rpow_add (hd j), sub_eq_add_neg]
        rw [mul_assoc, hmul]
        rw [show d j = b * (2 : ℝ) ^ j by rfl, Real.mul_rpow hb.le (by positivity),
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
          Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        ring
  calc
    (∑ i, s i ^ (-p)) ≤ (∑ i, ((if 1 ≤ s i then 1 else 0) +
        (∑ j ∈ range J, if i ∈ shell j then s i ^ (-p) else 0))) := sum_le_sum fun i _ => hcut i
    _ = (∑ i, if 1 ≤ s i then 1 else 0) + ∑ j ∈ range J, ∑ i ∈ shell j, s i ^ (-p) := by
      rw [sum_add_distrib, sum_comm (s := univ) (t := range J)]
      simp only [shell, sum_filter, mem_filter_univ]
    _ ≤ B * K + ∑ j ∈ range J, D * K * b ^ (1 - p) * ((2 : ℝ) ^ (1 - p)) ^ j := by
      apply add_le_add _ (sum_le_sum hshell)
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split <;> norm_num).trans ?_
      simpa using h.count_le
    _ = _ := by rw [mul_sum]

/-- For every inverse-radius power above one, summing the shell bounds costs `O((K/r)^p)`. -/
theorem GatedRadii.inverse_power_budget (h : GatedRadii a r K B D c) {p : ℝ}
    (hp : 1 < p) :
    (∑ i, (a i) ^ (-p)) ≤
      (B + D * c ^ (1 - p) / (1 - (2 : ℝ) ^ (1 - p))) * (K / r) ^ p := by
  let q : ℝ := (2 : ℝ) ^ (1 - p)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.rpow_zero 2]
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 (by linarith)
  have hk := h.crowd_pos
  have hc := h.gap_factor_pos
  have hr := h.radius_pos
  have hkpow : K ≤ K ^ p := by
    nth_rw 1 [← Real.rpow_one K]
    exact (Real.rpow_le_rpow_left_iff (by linarith [h.crowd_ge_four])).2 hp.le
  have hgeom (J : ℕ) : (∑ j ∈ range J, q ^ j) ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).2
    rw [geom_sum_mul_of_le_one hq1.le]
    linarith [pow_nonneg hq J]
  have hscale : K * (c / K) ^ (1 - p) = c ^ (1 - p) * K ^ p := by
    rw [Real.div_rpow hc.le hk.le, div_eq_mul_inv, ← Real.rpow_neg hk.le, mul_left_comm]
    congr 1
    nth_rw 1 [← Real.rpow_one K]
    rw [← Real.rpow_add hk]
    ring_nf
  have hnormalized : (∑ i, (a i / r) ^ (-p)) ≤
      (B + D * c ^ (1 - p) / (1 - q)) * K ^ p := by
    refine (h.normalized_moment_le (by linarith : 0 ≤ p)).trans ?_
    change B * K + D * K * (c / K) ^ (1 - p) * (∑ j ∈ range _, q ^ j) ≤ _
    have hnonneg : 0 ≤ D * K * (c / K) ^ (1 - p) := by positivity [h.shell_nonneg]
    refine (add_le_add (mul_le_mul_of_nonneg_left hkpow h.cap_nonneg)
      (mul_le_mul_of_nonneg_left (hgeom _) hnonneg)).trans_eq ?_
    rw [mul_assoc D, hscale]
    ring
  have hsum : (∑ i, (a i) ^ (-p)) = r ^ (-p) * ∑ i, (a i / r) ^ (-p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← Real.mul_rpow hr.le (div_nonneg (h.pos i).le hr.le)]
    congr 1
    field_simp
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left hnormalized (by positivity)).trans_eq ?_
  rw [Real.div_rpow hk.le hr.le, Real.rpow_neg hr.le]
  ring

/-- The inverse-radius sum has a logarithmic scale count at the critical power one. -/
theorem GatedRadii.inverse_radius_budget (h : GatedRadii a r K B D c) :
    (∑ i, (a i)⁻¹) ≤
      (B + D * (1 + (Real.log K - Real.log c) / Real.log 2)) * K / r := by
  let q := Real.log (K / c) / Real.log 2
  have hk := h.crowd_pos
  have hc := h.gap_factor_pos
  have hr := h.radius_pos
  have hq : 0 ≤ q := div_nonneg (Real.log_nonneg ((le_div_iff₀ hc).2 (by linarith [h.crowd_ge_four,
    h.gap_factor_le_one]))) (Real.log_nonneg (by norm_num))
  have hn := h.normalized_moment_le (p := 1) zero_le_one
  rw [sub_self, Real.rpow_zero, mul_one] at hn
  simp only [Real.rpow_neg_one, Real.rpow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hn
  have hnorm := hn.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hq).le (mul_nonneg h.shell_nonneg hk.le)))
  have hs : (∑ i, (a i)⁻¹) = (∑ i, (a i / r)⁻¹) / r := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [inv_div]
    field_simp
  rw [hs, div_le_div_iff_of_pos_right hr]
  refine hnorm.trans_eq ?_
  rw [show q = (Real.log K - Real.log c) / Real.log 2 by simp [q, Real.log_div hk.ne' hc.ne']]
  ring

end ThermalCrystals.BlobBudget
