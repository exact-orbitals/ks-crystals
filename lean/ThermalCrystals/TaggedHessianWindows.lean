module

public import ThermalCrystals.CountCutoffFunctions
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! # The shells of the count

The function `G_j(n) = shellProfile ((1 + n) / 2^j)` is one for `2^j ≤ 1 + n ≤ 2^{j+1}` and zero
outside `2^{j-1} ≤ 1 + n ≤ 2^{j+2}`. At most five of these functions are nonzero at one count, and
the derivatives of `G_j` are of the order `2^{-j}` and `4^{-j}`. -/

@[expose] public noncomputable section
open Set Filter Topology
open scoped ContDiff Classical
namespace ThermalCrystals.Interacting.TaggedHessian

/-- A smooth function with values in `[0, 1]` that is one on `[1, 2]` and zero outside `[1/2,
4]`. -/
def shellProfile (t : ℝ) : ℝ := Real.smoothTransition (2*t-1) * Real.smoothTransition (4-t)

theorem shellProfile_smooth : ContDiff ℝ ∞ shellProfile :=
  (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 2*t-1))).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 4-t)))

theorem shellProfile_range (t : ℝ) : shellProfile t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

theorem shellProfile_plateau {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 2) : shellProfile t = 1 := by
  rw [shellProfile,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*t-1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4-t),mul_one]

theorem shellProfile_vanish {t : ℝ} (off : t ≤ 1/2 ∨ 4 ≤ t) : shellProfile t = 0 := by
  rcases off with low|high
  · rw [shellProfile,Real.smoothTransition.zero_of_nonpos (by linarith : 2*t-1 ≤ 0),zero_mul]
  · rw [shellProfile,Real.smoothTransition.zero_of_nonpos (by linarith : 4-t ≤ 0),mul_zero]

/-- The smooth cutoff `G_j` to the counts with `1 + n` of the order `2^j`. -/
def shellCutoff (j : ℕ) (count : ℝ) := shellProfile ((1+count)/2^j)

theorem shellCutoff_smooth (j : ℕ) : ContDiff ℝ ∞ (shellCutoff j) :=
  shellProfile_smooth.comp ((contDiff_const.add contDiff_id).div_const _)

/-- The interval of the counts that contains the support of `G_j`. -/
def padded (j : ℕ) (count : ℝ) : Prop :=
  (2:ℝ)^j / 2 ≤ 1+count ∧ 1+count ≤ 4*2^j

/-- At every count some `G_j` is one. -/
theorem shellCutoff_covers {m : ℝ} (hm : 0 ≤ m) : ∃ j,shellCutoff j m = 1 := by
  obtain ⟨j,h,hi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1+m) (by norm_num : (1:ℝ)<2)
  apply Exists.intro j
  apply shellProfile_plateau
  · exact (one_le_div (by positivity)).mpr h
  · rw [div_le_iff₀ (by positivity)]
    rw [pow_succ] at hi
    linarith

theorem shellCutoff_off {j : ℕ} {m : ℝ} (off : ¬ padded j m) : shellCutoff j m = 0 := by
  apply shellProfile_vanish
  unfold padded at off
  push Not at off
  by_cases low : 1+m ≤ 2^j/2
  · exact Or.inl ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · exact Or.inr ((le_div_iff₀ (by positivity)).mpr (by linarith [off (by linarith)]))

/-- Every count lies in at most five of the intervals. -/
theorem padded_sum_le {m : ℝ} (hm : 0 ≤ m) (F : Finset ℕ) :
    ∑ j ∈ F,(if padded j m then (1:ℝ) else 0) ≤ 5 := by
  classical
  obtain ⟨b,lo,hi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1+m) (by norm_num : (1:ℝ)<2)
  rw [pow_succ] at hi
  have inside (j) (hj : padded j m) : j ∈ Finset.Icc (b-2) (b+2) := by
    rw [Finset.mem_Icc]
    constructor
    · by_contra h
      have far : j+3 ≤ b := by omega
      have gap := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) far
      rw [pow_add] at gap
      nlinarith [hj.2,show (0:ℝ)<2^j by positivity]
    · by_contra h
      have far : b+3 ≤ j := by omega
      have gap := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) far
      rw [pow_add] at gap
      nlinarith [hj.1,show (0:ℝ)<2^b by positivity]
  simp only [Finset.sum_boole]
  have bound := Finset.card_le_card (show F.filter (fun j => padded j m) ⊆ Finset.Icc (b-2) (b+2) from
    fun j hj => inside j (Finset.mem_filter.mp hj).2)
  rw [Nat.card_Icc] at bound
  exact_mod_cast (show (F.filter (fun j => padded j m)).card ≤ 5 by omega)

private theorem profile_support : tsupport shellProfile ⊆ Icc (1/2:ℝ) 4 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra off
  apply ht
  apply shellProfile_vanish
  simp only [mem_Icc,not_and_or,not_le] at off
  exact off.imp le_of_lt le_of_lt

/-- The derivatives of `G_j` are at most `B / 2^j` and `B / 4^j`, and they vanish outside its
interval. -/
theorem shellCutoff_derivatives : ∃ B ≥ (0:ℝ), ∀ j m,
    let K := (2:ℝ)^j
    |deriv (shellCutoff j) m| ≤ (if padded j m then B / K else 0) ∧
    |deriv (deriv (shellCutoff j)) m| ≤ (if padded j m then B / K^2 else 0) := by
  have ds : ContDiff ℝ ∞ (deriv shellProfile) := shellProfile_smooth.deriv'
  obtain ⟨B₁,h₁⟩ := (isCompact_Icc (a:=(1/2:ℝ)) (b:=4)).exists_bound_of_continuousOn ds.continuous.continuousOn
  obtain ⟨B₂,h₂⟩ := (isCompact_Icc (a:=(1/2:ℝ)) (b:=4)).exists_bound_of_continuousOn (ds.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 (max B₁ B₂),le_max_left ..,?_⟩
  intro j m K
  let u (t : ℝ) := (1+t)/K
  have hp : 0 < K := by dsimp [K]; positivity
  have arg (t) : HasDerivAt u (1/K) t := ((hasDerivAt_id t).const_add 1).div_const K
  have formula (t) : deriv (shellCutoff j) t = deriv shellProfile (u t) / K := by
    change deriv (shellProfile ∘ u) t = _
    simpa only [div_eq_mul_inv,one_mul] using (((shellProfile_smooth.differentiable (by simp) _).hasDerivAt).comp t (arg t)).deriv
  have formula₂ : deriv (deriv (shellCutoff j)) m = deriv (deriv shellProfile) (u m) / K^2 := by
    rw [show deriv (shellCutoff j) = (fun t => deriv shellProfile (u t) / K) from funext formula]
    have h := ((((ds.differentiable (by simp) _).hasDerivAt).comp m (arg m)).div_const K).deriv
    exact h.trans (by ring)
  rw [formula₂,formula,abs_div,abs_div,abs_of_pos hp,abs_of_pos (sq_pos_of_pos hp)]
  by_cases act : padded j m
  · have hu : u m ∈ Icc (1/2:ℝ) 4 :=
      ⟨(le_div_iff₀ hp).mpr (by linarith [act.1]),(div_le_iff₀ hp).mpr act.2⟩
    simp only [ite_eq_left act]
    constructor
    · exact div_le_div_of_nonneg_right ((h₁ _ hu).trans ((le_max_left ..).trans (le_max_right ..))) hp.le
    · exact div_le_div_of_nonneg_right ((h₂ _ hu).trans ((le_max_right ..).trans (le_max_right ..))) (sq_nonneg _)
  · have hu : u m ∉ Icc (1/2:ℝ) 4 := fun h => act ⟨by linarith [(le_div_iff₀ hp).mp h.1], (div_le_iff₀ hp).mp h.2⟩
    have d₁ : deriv shellProfile (u m) = 0 := by
      by_contra nz
      exact hu (profile_support (support_deriv_subset nz))
    have d₂ : deriv (deriv shellProfile) (u m) = 0 := by
      by_contra nz
      exact hu (profile_support (tsupport_deriv_subset (support_deriv_subset nz)))
    simp [act,d₁,d₂]

end ThermalCrystals.Interacting.TaggedHessian
