import ThermalCrystals.Ground.HarmonicTangent.HomogeneousGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open Filter Topology Set
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def powerSum (N : ℕ) (A : ℕ → E) (s : ℝ) : E :=
  ∑ j ∈ Finset.range (N + 1), s ^ j • A j

lemma powerSum_zero (A : ℕ → E) (s : ℝ) : powerSum 0 A s = A 0 := by
  simp [powerSum]

lemma powerSum_succ (N : ℕ) (A : ℕ → E) (s : ℝ) :
    powerSum (N + 1) A s = A 0 + s • powerSum N (fun j => A (j + 1)) s := by
  rw [powerSum, Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, pow_zero, zero_add, one_smul]
  rw [add_comm]
  congr 1
  simp only [powerSum, Finset.smul_sum, smul_smul, pow_succ, mul_comm]

lemma continuous_powerSum (N : ℕ) (A : ℕ → E) : Continuous (powerSum N A) := by
  unfold powerSum
  fun_prop

lemma tendsto_powerSum_nhdsGT_zero (N : ℕ) (A : ℕ → E) :
    Tendsto (powerSum N A) (𝓝[>] 0) (𝓝 (A 0)) := by
  have h : Tendsto (powerSum N A) (𝓝 (0 : ℝ)) (𝓝 (powerSum N A 0)) :=
    (continuous_powerSum N A).continuousAt
  have h' := h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [powerSum, Finset.sum_range_succ'] using h'

lemma tendsto_rpow_nhdsGT_zero {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun s : ℝ => s ^ q) (𝓝[>] 0) (𝓝 (0 ^ q)) :=
  (Real.continuous_rpow_const hq).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

lemma tendsto_powerSum_zero_of_bound {N : ℕ} {A : ℕ → E} {q : ℝ} (hq : 0 < q)
    (h : ∃ C : ℝ, ∀ s > 0, ‖powerSum N A s‖ ≤ C * s ^ q) :
    Tendsto (powerSum N A) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := h
  have hr : Tendsto (fun s : ℝ => C * s ^ q) (𝓝[>] 0) (𝓝 0) := by
    have hp := tendsto_rpow_nhdsGT_zero hq.le
    simpa only [Real.zero_rpow hq.ne', mul_zero] using tendsto_const_nhds.mul hp
  apply squeeze_zero_norm' _ hr
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hC s hs

lemma powerSum_coeff_zero_of_bound {N : ℕ} {A : ℕ → E} {q : ℝ}
    (h : ∃ C : ℝ, ∀ s > 0, ‖powerSum N A s‖ ≤ C * s ^ q) :
    ∀ j ≤ N, (j : ℝ) < q → A j = 0 := by
  induction N generalizing A q with
  | zero =>
      intro j hj hjq
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      have hq : 0 < q := by exact_mod_cast hjq
      have hz := tendsto_powerSum_zero_of_bound (E := E) hq h
      have ha := tendsto_powerSum_nhdsGT_zero 0 A
      exact (tendsto_nhds_unique hz ha).symm
  | succ N ih =>
      intro j hj hjq
      have hq : 0 < q := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hzero : A 0 = 0 := by
        have hz := tendsto_powerSum_zero_of_bound (E := E) hq h
        have ha := tendsto_powerSum_nhdsGT_zero (N + 1) A
        exact (tendsto_nhds_unique hz ha).symm
      have hshift : ∃ C : ℝ, ∀ s > 0,
          ‖powerSum N (fun j => A (j + 1)) s‖ ≤ C * s ^ (q - 1) := by
        obtain ⟨C, hC⟩ := h
        refine ⟨C, fun s hs => ?_⟩
        have hb := hC s hs
        rw [powerSum_succ, hzero, zero_add, norm_smul, Real.norm_of_nonneg hs.le] at hb
        calc
          ‖powerSum N (fun j => A (j + 1)) s‖ ≤ (C * s ^ q) / s :=
            (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hb)
          _ = C * s ^ (q - 1) := by
            rw [Real.rpow_sub_one hs.ne']
            ring
      cases j with
      | zero => exact hzero
      | succ j =>
          apply ih hshift j (Nat.succ_le_succ_iff.mp hj)
          have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_num
          rw [hcast] at hjq
          linarith

lemma powerSum_eq_zero_coefficients {N : ℕ} {A : ℕ → ℝ}
    (h : ∀ s > 0, powerSum N A s = 0) : ∀ j ≤ N, A j = 0 := by
  induction N generalizing A with
  | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa only [powerSum_zero] using h 1 zero_lt_one
  | succ N ih =>
      have hzero : A 0 = 0 := by
        have hs := tendsto_powerSum_nhdsGT_zero (N + 1) A
        have heq : powerSum (N + 1) A =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with s hs'
          exact h s hs'
        exact tendsto_nhds_unique (hs.congr' heq) tendsto_const_nhds
      have hshift : ∀ s > 0, powerSum N (fun j => A (j + 1)) s = 0 := by
        intro s hs
        have hb := h s hs
        rw [powerSum_succ, hzero, zero_add] at hb
        have hs0 : s ≠ 0 := hs.ne'
        exact (smul_eq_zero.mp hb).resolve_left hs0
      intro j hj
      cases j with
      | zero => exact hzero
      | succ j => exact ih hshift j (Nat.succ_le_succ_iff.mp hj)

lemma powerSum_eq_rpow_exists_nat {N : ℕ} {A : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ s > 0, powerSum N A s = s ^ q) :
    ∃ m ≤ N, q = (m : ℝ) ∧ ∀ j ≤ N, j ≠ m → A j = 0 := by
  induction N generalizing A q with
  | zero =>
      have hA : A 0 = 0 ^ q := by
        have hs := tendsto_powerSum_nhdsGT_zero 0 A
        have hr := tendsto_rpow_nhdsGT_zero hq
        apply tendsto_nhds_unique hs
        apply hr.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs'
        exact (h s hs').symm
      have h1 := h 1 zero_lt_one
      rw [powerSum_zero, Real.one_rpow] at h1
      by_cases hq0 : q = 0
      · refine ⟨0, le_rfl, by simp [hq0], ?_⟩
        intro j hj hjm
        have : j = 0 := Nat.eq_zero_of_le_zero hj
        subst j
        exact (hjm rfl).elim
      · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
        rw [Real.zero_rpow hq0] at hA
        rw [hA] at h1
        norm_num at h1
  | succ N ih =>
      have hA : A 0 = 0 ^ q := by
        have hs := tendsto_powerSum_nhdsGT_zero (N + 1) A
        have hr := tendsto_rpow_nhdsGT_zero hq
        apply tendsto_nhds_unique hs
        apply hr.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs'
        exact (h s hs').symm
      by_cases hq0 : q = 0
      · simp [hq0] at hA
        have hshift : ∀ s > 0, powerSum N (fun j => A (j + 1)) s = 0 := by
          intro s hs
          have hb := h s hs
          rw [powerSum_succ, hA, hq0, Real.rpow_zero] at hb
          have hs0 : s ≠ 0 := hs.ne'
          have hb' : s • powerSum N (fun j => A (j + 1)) s = 0 := by
            apply add_left_cancel (a := (1 : ℝ))
            simpa only [add_zero] using hb
          exact (smul_eq_zero.mp hb').resolve_left hs0
        refine ⟨0, Nat.zero_le _, by simp [hq0], ?_⟩
        intro j hj hjm
        cases j with
        | zero => exact (hjm rfl).elim
        | succ j => exact powerSum_eq_zero_coefficients hshift j (Nat.succ_le_succ_iff.mp hj)
      · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
        rw [Real.zero_rpow hq0] at hA
        have hshift : ∀ s > 0, powerSum N (fun j => A (j + 1)) s = s ^ (q - 1) := by
          intro s hs
          have hb := h s hs
          rw [powerSum_succ, hA, zero_add] at hb
          have hb' : powerSum N (fun j => A (j + 1)) s = s ^ q / s := by
            apply (eq_div_iff hs.ne').2
            simpa only [smul_eq_mul, mul_comm] using hb
          rw [hb', ← Real.rpow_sub_one hs.ne']
        by_cases hq1 : 1 ≤ q
        · obtain ⟨m, hm, hqm, hcoeff⟩ := ih (by linarith) hshift
          refine ⟨m + 1, Nat.succ_le_succ hm, ?_, ?_⟩
          · rw [Nat.cast_add, Nat.cast_one]
            linarith
          · intro j hj hjm
            cases j with
            | zero => exact hA
            | succ j =>
                apply hcoeff j (Nat.succ_le_succ_iff.mp hj)
                intro hjeq
                apply hjm
                exact congrArg Nat.succ hjeq
        · have hqlt : q < 1 := lt_of_not_ge hq1
          have hdiv : Tendsto (fun s : ℝ => s ^ (q - 1)) (𝓝[>] 0) atTop :=
            tendsto_rpow_neg_nhdsGT_zero (by linarith)
          have hs := tendsto_powerSum_nhdsGT_zero N (fun j => A (j + 1))
          have hnhds : Tendsto (fun s : ℝ => s ^ (q - 1)) (𝓝[>] 0)
              (𝓝 (A (0 + 1))) := by
            apply hs.congr'
            filter_upwards [self_mem_nhdsWithin] with s hs'
            exact hshift s hs'
          exact (not_tendsto_nhds_of_tendsto_atTop hdiv _ hnhds).elim

lemma complexPowerSum_eq_rpow_exists_nat {N : ℕ} {A : ℕ → ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ s > 0, powerSum N A s = (s ^ q : ℝ)) :
    ∃ m ≤ N, q = (m : ℝ) ∧ ∀ j ≤ N, j ≠ m → A j = 0 := by
  have hsmul_re (r : ℝ) (z : ℂ) : (r • z).re = r * z.re := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp [smul_eq_mul]
  have hsmul_im (r : ℝ) (z : ℂ) : (r • z).im = r * z.im := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp [smul_eq_mul]
  have hre : ∀ s > 0, powerSum N (fun j => (A j).re) s = s ^ q := by
    intro s hs
    have hh := congrArg Complex.re (h s hs)
    simpa only [powerSum, Complex.re_sum, hsmul_re, Complex.ofReal_re,
      smul_eq_mul] using hh
  have him : ∀ s > 0, powerSum N (fun j => (A j).im) s = 0 := by
    intro s hs
    have hh := congrArg Complex.im (h s hs)
    simpa only [powerSum, Complex.im_sum, hsmul_im, Complex.ofReal_im,
      smul_eq_mul] using hh
  obtain ⟨m, hm, hqm, hcoeff⟩ := powerSum_eq_rpow_exists_nat hq hre
  refine ⟨m, hm, hqm, fun j hj hjm => ?_⟩
  apply Complex.ext
  · exact hcoeff j hj hjm
  · exact powerSum_eq_zero_coefficients him j hj

end ThermalCrystals.Ground.HarmonicTangent
