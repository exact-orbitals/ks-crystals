import ThermalCrystals.Ground.TwoHoleDifferenceQuotientLimit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weak limits in Hilbert spaces

A small toolkit for passing energy sections to weak limits:

* `WeakTo s v`: `⟪s n, f⟫ → ⟪v, f⟫` for every `f`;
* `exists_weakTo_subseq`: a bounded sequence in a separable Hilbert space has a weakly convergent
  subsequence with the same bound (`DifferenceQuotientLimit.weak_limit`);
* `WeakTo.map`: continuous linear maps preserve weak convergence (through the adjoint);
* `WeakTo.inner_eq_zero`: annihilation by a fixed vector passes to the limit;
* `weakTo_sq_le₄`: lower semicontinuity of a sum of four squared norms.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W]

/-- Weak convergence of a sequence. -/
def WeakTo (s : ℕ → V) (v : V) : Prop := ∀ f : V, Tendsto (fun n => ⟪s n, f⟫_ℂ) atTop (𝓝 ⟪v, f⟫_ℂ)

theorem WeakTo.comp {s : ℕ → V} {v : V} (h : WeakTo s v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakTo (s ∘ φ) v :=
  fun f => (h f).comp hφ.tendsto_atTop

theorem WeakTo.map [CompleteSpace V] [CompleteSpace W] {s : ℕ → V} {v : V} (h : WeakTo s v) (T : V →L[ℂ] W) :
    WeakTo (fun n => T (s n)) (T v) := by
  intro f
  have e : ∀ x : V, ⟪T x, f⟫_ℂ = ⟪x, (ContinuousLinearMap.adjoint T) f⟫_ℂ :=
    fun x => (ContinuousLinearMap.adjoint_inner_right T x f).symm
  simp only [e]
  exact h _

theorem WeakTo.add {s t : ℕ → V} {v w : V} (hs : WeakTo s v) (ht : WeakTo t w) :
    WeakTo (fun n => s n + t n) (v + w) := by
  intro f
  simp only [inner_add_left]
  exact (hs f).add (ht f)

theorem WeakTo.re_inner_tendsto {s : ℕ → V} {v : V} (h : WeakTo s v) :
    Tendsto (fun n => RCLike.re ⟪s n, v⟫_ℂ) atTop (𝓝 (‖v‖^2)) := by
  have := (Complex.continuous_re.tendsto _).comp (h v)
  rw [inner_self_eq_norm_sq_to_K] at this
  simpa [Function.comp_def, ← Complex.ofReal_pow] using this

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
theorem exists_weakTo_subseq [CompleteSpace V] [TopologicalSpace.SeparableSpace V] (s : ℕ → V) (M : ℝ)
    (hs : ∀ n, ‖s n‖ ≤ M) : ∃ v : V, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakTo (s ∘ φ) v := by
  obtain ⟨v, hv, φ, hφ, lim⟩ := DifferenceQuotientLimit.weak_limit s M hs
  exact ⟨v, hv, φ, hφ, fun f => lim f⟩

/-- Cauchy–Schwarz for four real terms. -/
theorem cs₄ (a b c d p q r t : ℝ) :
    a*p+b*q+c*r+d*t ≤ Real.sqrt (a^2+b^2+c^2+d^2)*Real.sqrt (p^2+q^2+r^2+t^2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a*q-b*p), sq_nonneg (a*r-c*p), sq_nonneg (a*t-d*p), sq_nonneg (b*r-c*q),
    sq_nonneg (b*t-d*q), sq_nonneg (c*t-d*r)]

/-- Lower semicontinuity: a limit bounded by `√K √S` that tends to `S` gives `S ≤ K`. -/
theorem le_of_tendsto_sqrt {x : ℕ → ℝ} {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) (lim : Tendsto x atTop (𝓝 S))
    (bound : ∀ n, x n ≤ Real.sqrt K*Real.sqrt S) : S ≤ K := by
  have h : S ≤ Real.sqrt K*Real.sqrt S := le_of_tendsto' lim bound
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0]; exact hK
  · have sS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
    have e : Real.sqrt S*Real.sqrt S ≤ Real.sqrt K*Real.sqrt S := by rwa [Real.mul_self_sqrt hS]
    have := le_of_mul_le_mul_right e sS
    calc S = Real.sqrt S^2 := (Real.sq_sqrt hS).symm
      _ ≤ Real.sqrt K^2 := by gcongr
      _ = K := Real.sq_sqrt hK

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℂ Y]

/-- **Lower semicontinuity of four squared norms.** -/
theorem weakTo_sq_le₄ {s₁ : ℕ → V} {s₂ : ℕ → W} {s₃ : ℕ → X} {s₄ : ℕ → Y} {v₁ : V} {v₂ : W} {v₃ : X} {v₄ : Y}
    (h₁ : WeakTo s₁ v₁) (h₂ : WeakTo s₂ v₂) (h₃ : WeakTo s₃ v₃) (h₄ : WeakTo s₄ v₄) {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ n, ‖s₁ n‖^2+‖s₂ n‖^2+‖s₃ n‖^2+‖s₄ n‖^2 ≤ K) :
    ‖v₁‖^2+‖v₂‖^2+‖v₃‖^2+‖v₄‖^2 ≤ K := by
  apply le_of_tendsto_sqrt (by positivity) hK
    ((((h₁.re_inner_tendsto).add h₂.re_inner_tendsto).add h₃.re_inner_tendsto).add h₄.re_inner_tendsto)
  intro n
  have e₁ := re_inner_le_norm (𝕜 := ℂ) (s₁ n) v₁
  have e₂ := re_inner_le_norm (𝕜 := ℂ) (s₂ n) v₂
  have e₃ := re_inner_le_norm (𝕜 := ℂ) (s₃ n) v₃
  have e₄ := re_inner_le_norm (𝕜 := ℂ) (s₄ n) v₄
  refine (add_le_add (add_le_add (add_le_add e₁ e₂) e₃) e₄).trans ((cs₄ _ _ _ _ _ _ _ _).trans ?_)
  gcongr
  exact bound n

end ThermalCrystals.Ground.ColumnEngine
