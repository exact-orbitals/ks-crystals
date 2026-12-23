module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! # Averages of implicit steps

`Q` is the form space of a positive self-adjoint operator `A` on `K`, with inclusion `ι`; the
relation `A x = y` is read in the weak form `⟨x, θ⟩ = ⟨ι y, ι θ⟩` for all `θ` in `Q`. Starting from
`u₀ = u₁ = v` the implicit scheme `κ² (u_{k+1} - 2 u_k + u_{k-1}) + A u_{k+1} = 0` loses energy, and
an exponential weight grows by at most the factor `6` in each step. A double average over `M²`
steps with `κ = 2 M / τ` is therefore bounded in the domain of `A`, stays within `τ ‖v‖` of `v`,
and is exponentially small where the weight is large. The weak limit `M → ∞` vanishes there
(`exists_averaged_resolvent`).
-/

@[expose] public noncomputable section
open Filter Metric InnerProductSpace
open scoped InnerProductSpace Topology NNReal

namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## One step -/

/-- The weak resolvent equation `(1 + κ² ι* ι) u = κ² ι* f` has a solution. -/
theorem exists_implicit_step (ι : Q →L[ℂ] K) (κ : ℝ) (f : K) :
    ∃ u : Q, ∀ θ, inner ℂ u θ = (κ : ℂ) ^ 2 * inner ℂ (f - ι u) (ι θ) := by
  let T : Q →L[ℂ] Q := ContinuousLinearMap.id ℂ Q + ((κ : ℂ) ^ 2) • (ι.adjoint ∘L ι)
  have pair (x θ : Q) : inner ℂ (T x) θ = inner ℂ x θ + (κ : ℂ) ^ 2 * inner ℂ (ι x) (ι θ) := by
    simp [T, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  have unit : IsUnit T := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T (c := 1) one_pos fun x => ?_
    have re : (inner ℂ (T x) x).re = ‖x‖ ^ 2 + κ ^ 2 * ‖ι x‖ ^ 2 := by
      rw [pair, ← Complex.ofReal_pow, Complex.add_re, Complex.re_ofReal_mul,
        show (inner ℂ x x).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) x,
        show (inner ℂ (ι x) (ι x)).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) (ι x)]
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [re, NNReal.coe_one, mul_one]
    nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg ‖ι x‖)]
  obtain ⟨u, hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 unit).2
    (((κ : ℂ) ^ 2) • ι.adjoint f)
  refine ⟨u, fun θ => ?_⟩
  have h := pair u θ
  rw [hu, inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at h
  simp only [map_pow, Complex.conj_ofReal] at h
  rw [inner_sub_left]
  linear_combination -h

/-- One step of the scheme from `a`, `b` to `u`: the weak equation, the loss of energy and the
growth of a weight `W` whose localization error is at most `κ² / 2`. -/
theorem exists_implicit_step_bounds (ι : Q →L[ℂ] K) {κ : ℝ} (hκ : 0 < κ) (W : K →L[ℂ] K)
    (B : Q → Q) (intertwine : ∀ z, ι (B z) = W (ι z))
    (symmetric : ∀ z y, inner ℂ z (W y) = inner ℂ (W z) y)
    (ims : ∀ z, ‖B z‖ ^ 2 ≤ (inner ℂ z (B (B z))).re + κ ^ 2 / 2 * ‖W (ι z)‖ ^ 2) (a b : Q) :
    ∃ u : Q, (∀ θ, inner ℂ u θ = inner ℂ (ι (-(κ : ℂ) ^ 2 • ((u - b) - (b - a)))) (ι θ)) ∧
      κ ^ 2 * ‖ι (u - b)‖ ^ 2 + ‖u‖ ^ 2 ≤ κ ^ 2 * ‖ι (b - a)‖ ^ 2 + ‖b‖ ^ 2 ∧
      ‖W (ι u)‖ ≤ 2 * ‖W ((2 : ℂ) • ι b - ι a)‖ := by
  obtain ⟨u, hu⟩ := exists_implicit_step ι κ ((2 : ℂ) • ι b - ι a)
  have weak (θ : Q) : inner ℂ u θ = -(κ : ℂ) ^ 2 * inner ℂ (ι (u - b) - ι (b - a)) (ι θ) := by
    rw [hu θ, neg_mul, ← mul_neg, ← inner_neg_left]
    congr 2
    simp only [map_sub, two_smul]
    abel
  refine ⟨u, fun θ => ?_, ?_, ?_⟩
  · rw [weak θ, map_smul, inner_smul_left, map_sub]
    simp
  · have e := congrArg Complex.re (weak (u - b))
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.re_ofReal_mul, inner_sub_left,
      Complex.sub_re] at e
    have q : (inner ℂ u (u - b)).re = (‖u‖ ^ 2 + ‖u - b‖ ^ 2 - ‖b‖ ^ 2) / 2 := by
      have h := norm_sub_sq (𝕜 := ℂ) u (u - b)
      rw [sub_sub_cancel] at h
      simp only [RCLike.re_eq_complex_re] at h
      linarith
    have k : (inner ℂ (ι (u - b)) (ι (u - b))).re = ‖ι (u - b)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    have c : (inner ℂ (ι (b - a)) (ι (u - b))).re ≤
        (‖ι (b - a)‖ ^ 2 + ‖ι (u - b)‖ ^ 2) / 2 := by
      have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (ι (b - a)) (ι (u - b)))
      nlinarith [sq_nonneg (‖ι (b - a)‖ - ‖ι (u - b)‖)]
    rw [q, k] at e
    nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg κ), sq_nonneg ‖u - b‖]
  · have e := congrArg Complex.re (hu (B (B u)))
    rw [intertwine, intertwine, symmetric, map_sub W, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      inner_sub_left, Complex.sub_re,
      show (inner ℂ (W (ι u)) (W (ι u))).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _] at e
    have c := (Complex.re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (W ((2 : ℂ) • ι b - ι a)) (W (ι u)))
    have h := ims u
    rw [e] at h
    by_contra! lt
    have pos : 0 < ‖W (ι u)‖ := (by positivity : (0 : ℝ) ≤ _).trans_lt lt
    have m := mul_lt_mul_of_pos_right lt pos
    have := mul_pos (sq_pos_of_pos hκ) (sub_pos.2 m)
    nlinarith [sq_nonneg ‖B u‖, mul_le_mul_of_nonneg_left c (sq_nonneg κ)]

/-! ## The sequence of steps -/

/-- A sequence of implicit steps that starts at `v` and `v`: `f k` moves at most `k ‖v‖ / κ` away
from `v`, and the weighted norm grows by at most the factor `6` in each step. -/
theorem exists_implicit_sequence (ι : Q →L[ℂ] K) {κ : ℝ} (hκ : 0 < κ) (W : K →L[ℂ] K)
    (B : Q → Q) (intertwine : ∀ z, ι (B z) = W (ι z))
    (symmetric : ∀ z y, inner ℂ z (W y) = inner ℂ (W z) y)
    (ims : ∀ z, ‖B z‖ ^ 2 ≤ (inner ℂ z (B (B z))).re + κ ^ 2 / 2 * ‖W (ι z)‖ ^ 2) (v : Q)
    (hv : W (ι v) = ι v) :
    ∃ f : ℕ → Q, (∀ k θ, inner ℂ (f (k + 2)) θ =
        inner ℂ (ι (-(κ : ℂ) ^ 2 • ((f (k + 2) - f (k + 1)) - (f (k + 1) - f k)))) (ι θ)) ∧
      ∀ k, ‖f k‖ ≤ ‖v‖ ∧ ‖ι (f k) - ι v‖ ≤ k * (κ⁻¹ * ‖v‖) ∧ ‖W (ι (f k))‖ ≤ 6 ^ k * ‖ι v‖ := by
  choose next weak energy weight using
    exists_implicit_step_bounds ι hκ W B intertwine symmetric ims
  let p : ℕ → Q × Q := fun k => (fun ab => (ab.2, next ab.1 ab.2))^[k] (v, v)
  have step (k : ℕ) : p (k + 1) = ((p k).2, next (p k).1 (p k).2) :=
    Function.iterate_succ_apply' _ k _
  have bound (k : ℕ) : κ ^ 2 * ‖ι ((p k).2 - (p k).1)‖ ^ 2 + ‖(p k).2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    induction k with
    | zero => simp [p]
    | succ k ih => rw [step]; exact (energy _ _).trans ih
  have speed (k : ℕ) : ‖ι ((p k).2 - (p k).1)‖ ≤ κ⁻¹ * ‖v‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hκ]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
    nlinarith [bound k, sq_nonneg ‖(p k).2‖]
  have grow (k : ℕ) : ‖W (ι (p k).1)‖ ≤ 6 ^ k * ‖ι v‖ ∧ ‖W (ι (p k).2)‖ ≤ 6 ^ k * ‖ι v‖ := by
    induction k with
    | zero => simp [p, hv]
    | succ k ih =>
      rw [step, pow_succ]
      refine ⟨ih.2.trans (by nlinarith [ih.2, norm_nonneg (W (ι (p k).2))]), ?_⟩
      refine (weight _ _).trans ?_
      have h := norm_sub_le ((2 : ℂ) • W (ι (p k).2)) (W (ι (p k).1))
      rw [norm_smul, Complex.norm_two, ← map_smul, ← map_sub] at h
      linarith [ih.1, ih.2]
  refine ⟨fun k => (p k).2, fun k θ => ?_, fun k => ⟨?_, ?_, (grow k).2⟩⟩
  · have h := weak (p (k + 1)).1 (p (k + 1)).2 θ
    simp only [step] at h ⊢
    exact h
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
    nlinarith [bound k, mul_nonneg (sq_nonneg κ) (sq_nonneg ‖ι ((p k).2 - (p k).1)‖)]
  · induction k with
    | zero => simp [p]
    | succ k ih =>
      have h := speed (k + 1)
      have e : (p (k + 1)).1 = (p k).2 := by rw [step]
      rw [e] at h
      calc ‖ι (p (k + 1)).2 - ι v‖
          = ‖ι ((p (k + 1)).2 - (p k).2) + (ι (p k).2 - ι v)‖ := by rw [map_sub]; abel_nf
        _ ≤ κ⁻¹ * ‖v‖ + k * (κ⁻¹ * ‖v‖) := (norm_add_le _ _).trans (add_le_add h ih)
        _ = _ := by push_cast; ring

/-! ## The double average -/

private theorem sum_second_difference {V : Type*} [AddCommGroup V] (f : ℕ → V) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      ((f (i + j + 2) - f (i + j + 1)) - (f (i + j + 1) - f (i + j))) =
      (f (m + m) - f m) - (f m - f 0) := by
  have row (i : ℕ) : ∑ j ∈ Finset.range m,
      ((f (i + j + 2) - f (i + j + 1)) - (f (i + j + 1) - f (i + j))) =
      (f (m + (i + 1)) - f (m + i)) - (f (i + 1) - f i) := by
    have h := Finset.sum_range_sub (fun j => f (i + j + 1) - f (i + j)) m
    simp only [add_zero, ← add_assoc] at h
    rw [h]
    congr 3 <;> ring
  rw [Finset.sum_congr rfl fun i _ => row i, Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun i => f (m + i)), Finset.sum_range_sub f, add_zero]

private theorem norm_double_average_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : ℕ → V) {m : ℕ} (hm : 0 < m) {C : ℝ} (h : ∀ k ≤ m + m, ‖f k‖ ≤ C) :
    ‖((m : ℂ) ^ 2)⁻¹ • ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f (i + j + 2)‖ ≤ C := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have sum : ‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f (i + j + 2)‖ ≤ (m : ℝ) ^ 2 * C := by
    calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, C := by
          refine norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => h _ ?_
          have := Finset.mem_range.1 hi
          have := Finset.mem_range.1 hj
          omega
      _ = _ := by simp; ring
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact sum

private theorem norm_second_difference_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {τ C : ℝ} (hτ : 0 < τ) {a b c : V} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) :
    ‖(-(4 / (τ : ℂ) ^ 2)) • ((a - b) - (b - c))‖ ≤ 16 * C / τ ^ 2 := by
  have h : ‖(a - b) - (b - c)‖ ≤ 4 * C := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_sub_le a b, norm_sub_le b c]
  rw [norm_smul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  norm_num
  calc _ ≤ 4 / τ ^ 2 * (4 * C) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The average of `M²` steps with `κ = 2 M / τ`. -/
theorem exists_double_average (ι : Q →L[ℂ] K) (P : K →L[ℂ] K) {b τ : ℝ} (hτ : 0 < τ)
    (hb : Real.log 6 + 1 ≤ b / τ) (v : Q) {M : ℕ} (hM : 0 < M)
    (weight : ∃ (W : K →L[ℂ] K) (B : Q → Q), (∀ z, ι (B z) = W (ι z)) ∧
      (∀ z y, inner ℂ z (W y) = inner ℂ (W z) y) ∧
      (∀ z, ‖B z‖ ^ 2 ≤ (inner ℂ z (B (B z))).re + (2 * M / τ) ^ 2 / 2 * ‖W (ι z)‖ ^ 2) ∧
      W (ι v) = ι v ∧ ∀ z, ‖P z‖ ≤ Real.exp (-(2 * M / τ * b)) * ‖W z‖) :
    ∃ x y : Q, ‖x‖ ≤ ‖v‖ ∧ ‖y‖ ≤ 16 * ‖v‖ / τ ^ 2 ∧
      (∀ θ, inner ℂ x θ = inner ℂ (ι y) (ι θ)) ∧ ‖ι x - ι v‖ ≤ τ * ‖v‖ ∧
      ‖P (ι x)‖ ≤ Real.exp (-(2 * M)) * ‖ι v‖ ∧
      ‖P (ι y)‖ ≤ 16 * (Real.exp (-(2 * M)) * ‖ι v‖) / τ ^ 2 := by
  obtain ⟨W, B, intertwine, symmetric, ims, hv, plateau⟩ := weight
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hκ : 0 < 2 * M / τ := by positivity
  obtain ⟨f, weak, bound⟩ :=
    exists_implicit_sequence ι hκ W B intertwine symmetric ims v hv
  have small (k : ℕ) (hk : k ≤ M + M) : ‖P (ι (f k))‖ ≤ Real.exp (-(2 * M)) * ‖ι v‖ := by
    have pow : (6 : ℝ) ^ k ≤ Real.exp (2 * M * Real.log 6) := by
      have h : 2 * (M : ℝ) * Real.log 6 = (M + M : ℕ) * Real.log 6 := by push_cast; ring
      rw [h, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact pow_le_pow_right₀ (by norm_num) hk
    calc _ ≤ Real.exp (-(2 * M / τ * b)) * (Real.exp (2 * M * Real.log 6) * ‖ι v‖) :=
          (plateau _).trans (mul_le_mul_of_nonneg_left ((bound k).2.2.trans
            (mul_le_mul_of_nonneg_right pow (norm_nonneg _))) (Real.exp_nonneg _))
      _ = Real.exp (-(2 * M / τ * b) + 2 * M * Real.log 6) * ‖ι v‖ := by
          rw [Real.exp_add, mul_assoc (Real.exp _)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
          have h := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * M)
          rw [show 2 * (M : ℝ) / τ * b = 2 * M * (b / τ) by ring]
          linarith
  have near (k : ℕ) (hk : k ≤ M + M) : ‖ι (f k) - ι v‖ ≤ τ * ‖v‖ := by
    refine (bound k).2.1.trans ?_
    have hk' : (k : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : k ≤ 2 * M)
    calc _ ≤ 2 * M * ((2 * M / τ)⁻¹ * ‖v‖) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = _ := by field_simp
  have scale : ((M : ℂ) ^ 2)⁻¹ * -((2 * M / τ : ℝ) : ℂ) ^ 2 = -(4 / (τ : ℂ) ^ 2) := by
    push_cast
    field_simp
    norm_num
  refine ⟨((M : ℂ) ^ 2)⁻¹ • ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f (i + j + 2),
    (-(4 / (τ : ℂ) ^ 2)) • ((f (M + M) - f M) - (f M - f 0)),
    norm_double_average_le f hM fun k _ => (bound k).1,
    norm_second_difference_le hτ (bound _).1 (bound _).1 (bound _).1, fun θ => ?_, ?_, ?_, ?_⟩
  · rw [← sum_second_difference f M, ← scale, mul_smul, map_smul, inner_smul_left,
      inner_smul_left, Finset.smul_sum, map_sum, sum_inner, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, map_sum, sum_inner, sum_inner]
    exact Finset.sum_congr rfl fun j _ => weak (i + j) θ
  · have h := norm_double_average_le (fun k => ι (f k) - ι v) hM near
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at h
    rw [show ((M : ℂ) ^ 2)⁻¹ * (M * M) = 1 by field_simp, one_smul] at h
    simpa only [map_smul, map_sum] using h
  · simpa only [map_smul, map_sum] using norm_double_average_le (fun k => P (ι (f k))) hM small
  · simpa only [map_smul, map_sub] using
      norm_second_difference_le hτ (small _ le_rfl) (small M (by omega)) (small 0 (by omega))

/-! ## The weak limit -/

/-- A bounded sequence has a weak limit along every ultrafilter. -/
theorem exists_weak_limit (F : Ultrafilter ℕ) {x : ℕ → Q} {C : ℝ} (h : ∀ k, ‖x k‖ ≤ C) :
    ∃ y : Q, ‖y‖ ≤ C ∧ ∀ z, Tendsto (fun k => inner ℂ (x k) z) F (𝓝 (inner ℂ y z)) := by
  have compact : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ Q) C) :=
    WeakDual.isCompact_closedBall _ _
  let T : ℕ → WeakDual ℂ Q := fun k => (toDual ℂ Q (x k)).toWeakDual
  obtain ⟨p, hp, lim⟩ := compact.ultrafilter_le_nhds (F.map T) (by
    refine Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun k => ?_))
    simpa [T] using h k)
  refine ⟨(toDual ℂ Q).symm p.toStrongDual, by simpa using hp, fun z => ?_⟩
  have h := ((WeakDual.eval_continuous z).tendsto p).comp (tendsto_iff_comap.2
    (map_le_iff_le_comap.1 lim))
  simpa [T, Function.comp_def, toDual_symm_apply] using h

private theorem weak_limit_eq_zero {F : Filter ℕ} [F.NeBot] (L : Q →L[ℂ] K) {x : ℕ → Q} {y : Q}
    (weak : ∀ z, Tendsto (fun k => inner ℂ (x k) z) F (𝓝 (inner ℂ y z)))
    (small : Tendsto (fun k => ‖L (x k)‖) F (𝓝 0)) : L y = 0 := by
  have h := weak (L.adjoint (L y))
  simp only [ContinuousLinearMap.adjoint_inner_right] at h
  have h₀ := (tendsto_zero_iff_norm_tendsto_zero.2 small).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := L y))
  rw [inner_zero_left] at h₀
  exact inner_self_eq_zero.1 (tendsto_nhds_unique h h₀)

/-- **Averaged resolvents.** Suppose for every `κ > 0` there is a weight that fixes `v`, has
localization error at most `κ² / 2` and is at least `exp (κ b)` on the range of `P`. If
`b / τ ≥ log 6 + 1` there is `x` in the domain of `A` with `P x = P (A x) = 0`,
`‖A x‖ ≤ 16 ‖v‖ / τ²` and `‖x - v‖ ≤ τ ‖v‖`. -/
theorem exists_averaged_resolvent (ι : Q →L[ℂ] K) (P : K →L[ℂ] K) {b τ : ℝ} (hτ : 0 < τ)
    (hb : Real.log 6 + 1 ≤ b / τ) (v : Q)
    (weight : ∀ κ : ℝ, 0 < κ → ∃ (W : K →L[ℂ] K) (B : Q → Q), (∀ z, ι (B z) = W (ι z)) ∧
      (∀ z y, inner ℂ z (W y) = inner ℂ (W z) y) ∧
      (∀ z, ‖B z‖ ^ 2 ≤ (inner ℂ z (B (B z))).re + κ ^ 2 / 2 * ‖W (ι z)‖ ^ 2) ∧
      W (ι v) = ι v ∧ ∀ z, ‖P z‖ ≤ Real.exp (-(κ * b)) * ‖W z‖) :
    ∃ x y : Q, ‖x‖ ≤ ‖v‖ ∧ ‖y‖ ≤ 16 * ‖v‖ / τ ^ 2 ∧
      (∀ θ, inner ℂ x θ = inner ℂ (ι y) (ι θ)) ∧ ‖ι x - ι v‖ ≤ τ * ‖v‖ ∧
      P (ι x) = 0 ∧ P (ι y) = 0 := by
  choose x y hx hy weak near smallx smally using fun k : ℕ =>
    exists_double_average ι P hτ hb v (Nat.succ_pos k) (weight _ (by positivity))
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨X, hX, limX⟩ := exists_weak_limit F hx
  obtain ⟨Y, hY, limY⟩ := exists_weak_limit F hy
  have decay (C : ℝ) :
      Tendsto (fun k : ℕ => Real.exp (-(2 * ((k + 1 : ℕ) : ℝ))) * C) F (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop two_pos
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h).mul_const C).mono_left hF
  refine ⟨X, Y, hX, hY, fun θ => ?_, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (limX θ) ?_
    simp only [weak, ← ContinuousLinearMap.adjoint_inner_right]
    exact limY _
  · have lim (z : K) : Tendsto (fun k => inner ℂ (ι (x k) - ι v) z) F
        (𝓝 (inner ℂ (ι X - ι v) z)) := by
      simp only [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right]
      exact (limX _).sub_const _
    have h := le_of_tendsto (lim (ι X - ι v)).norm (Eventually.of_forall fun k =>
      (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_right (near k) (norm_nonneg (ι X - ι v))))
    rw [inner_self_eq_norm_sq_to_K] at h
    by_contra! lt
    have pos : 0 < ‖ι X - ι v‖ := (by positivity : (0 : ℝ) ≤ τ * ‖v‖).trans_lt lt
    norm_cast at h
    rw [abs_of_nonneg (sq_nonneg _)] at h
    nlinarith
  · exact weak_limit_eq_zero (P ∘L ι) limX (squeeze_zero (fun _ => norm_nonneg _) smallx (decay _))
  · refine weak_limit_eq_zero (P ∘L ι) limY (squeeze_zero (fun _ => norm_nonneg _) smally ?_)
    simpa using ((decay ‖ι v‖).const_mul 16).div_const (τ ^ 2)

end ThermalCrystals.Ground
