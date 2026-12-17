import ThermalCrystals.Probes

/-!
# Scalar Fermi–Dirac calculus and Gibbs principle

This file proves the scalar occupation identities used in the thermal-crystal proof and the
strict variational principle for spin-summed binary entropy.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ThermalCrystals

/-- For positive inverse temperature, the Fermi–Dirac occupation is strictly decreasing in energy. -/
theorem fd_strictAnti {β : ℝ} (hβ : 0 < β) (μ : ℝ) : StrictAnti (fd β μ) := by
  intro x y hxy
  unfold fd
  have hexp : Real.exp (β * (x - μ)) < Real.exp (β * (y - μ)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy μ) hβ)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

/-- The exact inversion formula for a Fermi–Dirac occupation in `(0, 2)`. -/
theorem fd_eq_iff {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (ht2 : t < 2) (μ ε : ℝ) :
    fd β μ ε = t ↔ ε = μ + β⁻¹ * Real.log ((2 - t) / t) := by
  constructor
  · intro h
    have hden : (1 : ℝ) + Real.exp (β * (ε - μ)) ≠ 0 := by positivity
    have hmul : (2 : ℝ) = t * (1 + Real.exp (β * (ε - μ))) := by
      rw [fd, div_eq_iff hden] at h
      exact h
    have hexp : Real.exp (β * (ε - μ)) = (2 - t) / t := by
      apply (eq_div_iff ht.ne').2
      nlinarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    rw [← hlog]
    field_simp [hβ.ne']
    ring
  · intro h
    have hz : β * (ε - μ) = Real.log ((2 - t) / t) := by
      rw [h]
      field_simp [hβ.ne']
      ring
    unfold fd
    rw [hz, Real.exp_log (div_pos (sub_pos.mpr ht2) ht)]
    field_simp [ht.ne']
    ring

/-- Derivative of the Fermi–Dirac occupation in the energy variable. -/
theorem hasDerivAt_fd (β μ ε : ℝ) :
    HasDerivAt (fd β μ) (-(β / 2) * fd β μ ε * (2 - fd β μ ε)) ε := by
  have hlin : HasDerivAt (fun x : ℝ => β * (x - μ)) β ε := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id ε).sub_const μ).const_mul β
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (β * (x - μ)))
      (Real.exp (β * (ε - μ)) * β) ε := by
    simpa using hlin.exp.const_add 1
  have hdiv := (hasDerivAt_const ε (2 : ℝ)).div hden (by positivity)
  convert hdiv using 1
  · rfl
  · unfold fd
    field_simp [(by positivity : (1 : ℝ) + Real.exp (β * (ε - μ)) ≠ 0)]
    ring

/-- Spin-summed binary entropy of an occupation `t ∈ [0, 2]`, measured in nats. -/
def fdEntropy (t : ℝ) : ℝ :=
  2 * (Real.negMulLog (t / 2) + Real.negMulLog (1 - t / 2))

lemma fdEntropy_eq_two_mul_binEntropy (t : ℝ) :
    fdEntropy t = 2 * Real.binEntropy (t / 2) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rfl

/-- The spin-summed entropy is continuous everywhere, hence on its physical interval. -/
theorem continuous_fdEntropy : Continuous fdEntropy := by
  rw [show fdEntropy = fun t => 2 * Real.binEntropy (t / 2) from
    funext fdEntropy_eq_two_mul_binEntropy]
  fun_prop

/-- Spin-summed binary entropy is strictly concave on `[0, 2]`, including both endpoints. -/
theorem strictConcaveOn_fdEntropy : StrictConcaveOn ℝ (Set.Icc 0 2) fdEntropy := by
  refine ⟨convex_Icc 0 2, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : x / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxy' : x / 2 ≠ y / 2 := by
    intro h
    apply hxy
    linarith
  have h := Real.strictConcave_binEntropy.2 hx' hy' hxy' ha hb hab
  simp_rw [fdEntropy_eq_two_mul_binEntropy]
  convert mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < 2) using 1 <;>
    simp only [smul_eq_mul] <;> ring

private lemma sub_le_mul_log_div {n p : ℝ} (hn : 0 ≤ n) (hp : 0 < p) :
    n - p ≤ n * Real.log (n / p) := by
  have h := Real.self_sub_one_le_mul_log (div_nonneg hn hp.le)
  have hmul := mul_le_mul_of_nonneg_left h hp.le
  convert hmul using 1 <;> field_simp [hp.ne']

private lemma sub_lt_mul_log_div {n p : ℝ} (hn : 0 ≤ n) (hp : 0 < p) (hnp : n ≠ p) :
    n - p < n * Real.log (n / p) := by
  have hdiv : n / p ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hp.ne']
    exact hnp
  have h := Real.self_sub_one_lt_mul_log (div_nonneg hn hp.le) hdiv
  have hmul := mul_lt_mul_of_pos_left h hp
  convert hmul using 1 <;> field_simp [hp.ne']

private lemma binary_kl_nonneg {n p : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ n * (Real.log n - Real.log p) +
      (1 - n) * (Real.log (1 - n) - Real.log (1 - p)) := by
  have h1 := sub_le_mul_log_div hn0 hp0
  have h2 := sub_le_mul_log_div (sub_nonneg.mpr hn1) (sub_pos.mpr hp1)
  have hid1 : n * Real.log (n / p) = n * (Real.log n - Real.log p) := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [Real.log_div hn hp0.ne']
  have hid2 : (1 - n) * Real.log ((1 - n) / (1 - p)) =
      (1 - n) * (Real.log (1 - n) - Real.log (1 - p)) := by
    by_cases hn : 1 - n = 0
    · simp [hn]
    · rw [Real.log_div hn (sub_pos.mpr hp1).ne']
  rw [hid1] at h1
  rw [hid2] at h2
  linarith

private lemma binary_kl_pos {n p : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hnp : n ≠ p) :
    0 < n * (Real.log n - Real.log p) +
      (1 - n) * (Real.log (1 - n) - Real.log (1 - p)) := by
  have h1 := sub_lt_mul_log_div hn0 hp0 hnp
  have h2 := sub_le_mul_log_div (sub_nonneg.mpr hn1) (sub_pos.mpr hp1)
  have hid1 : n * Real.log (n / p) = n * (Real.log n - Real.log p) := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [Real.log_div hn hp0.ne']
  have hid2 : (1 - n) * Real.log ((1 - n) / (1 - p)) =
      (1 - n) * (Real.log (1 - n) - Real.log (1 - p)) := by
    by_cases hn : 1 - n = 0
    · simp [hn]
    · rw [Real.log_div hn (sub_pos.mpr hp1).ne']
  rw [hid1] at h1
  rw [hid2] at h2
  linarith

private lemma fd_log_one_sub_div {β : ℝ} (hβ : 0 < β) (μ ε : ℝ) :
    β * (ε - μ) = Real.log ((1 - fd β μ ε / 2) / (fd β μ ε / 2)) := by
  have hf0 := fd_pos β μ ε
  have hf2 := fd_lt_two β μ ε
  have h := (fd_eq_iff hβ hf0 hf2 μ ε).mp rfl
  have ha : ε - μ = β⁻¹ * Real.log ((2 - fd β μ ε) / fd β μ ε) := by
    linarith
  have hratio : (2 - fd β μ ε) / fd β μ ε =
      (1 - fd β μ ε / 2) / (fd β μ ε / 2) := by
    field_simp [hf0.ne']
  rw [← hratio, ha]
  field_simp [hβ.ne']

private lemma fd_gibbs_gap {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc 0 2) (μ ε : ℝ) :
    ((ε - μ) * fd β μ ε - fdEntropy (fd β μ ε) / β) -
      ((ε - μ) * t - fdEntropy t / β) ≤ 0 ∧
    (t ≠ fd β μ ε →
      ((ε - μ) * fd β μ ε - fdEntropy (fd β μ ε) / β) -
        ((ε - μ) * t - fdEntropy t / β) < 0) := by
  set a : ℝ := ε - μ
  set f : ℝ := fd β μ ε
  set p : ℝ := f / 2
  set n : ℝ := t / 2
  have hf0 : 0 < f := fd_pos β μ ε
  have hf2 : f < 2 := fd_lt_two β μ ε
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hn0 : 0 ≤ n := by dsimp [n]; linarith [ht.1]
  have hn1 : n ≤ 1 := by dsimp [n]; linarith [ht.2]
  have hstat : β * a = Real.log (1 - p) - Real.log p := by
    rw [← Real.log_div (sub_pos.mpr hp1).ne' hp0.ne']
    exact fd_log_one_sub_div hβ μ ε
  have hf2p : f = 2 * p := by dsimp [p]; ring
  have ht2n : t = 2 * n := by dsimp [n]; ring
  have hdiff :
      β / 2 * ((a * f - fdEntropy f / β) - (a * t - fdEntropy t / β)) =
        -(n * (Real.log n - Real.log p) +
          (1 - n) * (Real.log (1 - n) - Real.log (1 - p))) := by
    rw [hf2p, ht2n]
    simp only [fdEntropy, Real.negMulLog]
    rw [show 2 * p / 2 = p by ring, show 2 * n / 2 = n by ring]
    calc
      _ = β * a * (p - n) +
          (p * Real.log p + (1 - p) * Real.log (1 - p) -
            (n * Real.log n + (1 - n) * Real.log (1 - n))) := by
        field_simp [hβ.ne']
        ring
      _ = _ := by linear_combination (p - n) * hstat
  have hnonneg := binary_kl_nonneg hn0 hn1 hp0 hp1
  have hpos : t ≠ f → 0 < n * (Real.log n - Real.log p) +
      (1 - n) * (Real.log (1 - n) - Real.log (1 - p)) := by
    intro htf
    apply binary_kl_pos hn0 hn1 hp0 hp1
    intro hnp
    apply htf
    dsimp [n, p] at hnp
    linarith
  have hnonpos : -(n * (Real.log n - Real.log p) +
      (1 - n) * (Real.log (1 - n) - Real.log (1 - p))) ≤ 0 := neg_nonpos.mpr hnonneg
  have hneg : t ≠ f → -(n * (Real.log n - Real.log p) +
      (1 - n) * (Real.log (1 - n) - Real.log (1 - p))) < 0 := by
    intro htf
    exact neg_neg_of_pos (hpos htf)
  rw [← hdiff] at hnonpos hneg
  constructor
  · have h := nonpos_of_mul_nonpos_right hnonpos (half_pos hβ)
    linarith
  · intro htf
    have h := neg_of_mul_neg_right (hneg htf) (half_pos hβ).le
    linarith

/-- **Strict scalar Gibbs principle.** The Fermi–Dirac occupation minimizes the grand-potential
density over all spin-summed occupations in `[0, 2]`. -/
theorem fd_gibbs {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc 0 2) (μ ε : ℝ) :
    (ε - μ) * fd β μ ε - fdEntropy (fd β μ ε) / β ≤
      (ε - μ) * t - fdEntropy t / β := by
  have h := (fd_gibbs_gap hβ ht μ ε).1
  linarith

/-- Equality in the scalar Gibbs principle holds exactly at the Fermi–Dirac occupation. -/
theorem fd_gibbs_eq_iff {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc 0 2) (μ ε : ℝ) :
    (ε - μ) * fd β μ ε - fdEntropy (fd β μ ε) / β =
      (ε - μ) * t - fdEntropy t / β ↔ t = fd β μ ε := by
  constructor
  · intro heq
    by_contra htf
    have hlt := (fd_gibbs_gap hβ ht μ ε).2 htf
    linarith
  · intro h
    rw [h]

/-- Explicit value of the scalar Gibbs minimum. -/
theorem fd_gibbs_value {β : ℝ} (hβ : 0 < β) (μ ε : ℝ) :
    (ε - μ) * fd β μ ε - fdEntropy (fd β μ ε) / β =
      -(2 / β) * Real.log (1 + Real.exp (-(β * (ε - μ)))) := by
  set a : ℝ := ε - μ
  set z : ℝ := β * a
  set f : ℝ := fd β μ ε
  set p : ℝ := f / 2
  have hf0 : 0 < f := fd_pos β μ ε
  have hf2 : f < 2 := fd_lt_two β μ ε
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hstat : z = Real.log (1 - p) - Real.log p := by
    dsimp [z]
    rw [← Real.log_div (sub_pos.mpr hp1).ne' hp0.ne']
    exact fd_log_one_sub_div (by assumption : 0 < β) μ ε
  have hf2p : f = 2 * p := by dsimp [p]; ring
  have hmin : β / 2 * (a * f - fdEntropy f / β) = Real.log (1 - p) := by
    rw [hf2p]
    simp only [fdEntropy, Real.negMulLog]
    rw [show 2 * p / 2 = p by ring]
    calc
      _ = z * p + (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
        dsimp [z]
        field_simp
        ring
      _ = _ := by linear_combination p * hstat
  have hp_val : p = (1 + Real.exp z)⁻¹ := by
    dsimp [p, f]
    unfold fd
    ring
  have h1p : 1 - p = (1 + Real.exp (-z))⁻¹ := by
    rw [hp_val, Real.exp_neg]
    have he : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have hd : (1 : ℝ) + Real.exp z ≠ 0 := by positivity
    field_simp [he, hd]
    ring
  have hlog : Real.log (1 - p) = -Real.log (1 + Real.exp (-z)) := by
    rw [h1p, Real.log_inv]
  apply (mul_left_cancel₀ (show β / 2 ≠ 0 by positivity))
  rw [hmin, hlog]
  dsimp [z, a]
  field_simp [hβ.ne']

end ThermalCrystals
