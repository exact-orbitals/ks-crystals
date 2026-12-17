import Mathlib

/-! # Shared analysis lemmas: TwoCentreGluing

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology

namespace TwoCentre.TheoremR

section Defs

variable {X : Type*} [MeasurableSpace X]

/-- A test class with a gradient operator. -/
structure TestClass (μ : Measure X) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The functions of the class. -/
  mem : Set (X → ℝ)
  /-- The (a.e.-defined) gradient. -/
  grad : (X → ℝ) → X → V
  /-- `∫ w f² < ∞`. -/
  memLp : ∀ f ∈ mem, MemLp f 2 μ
  /-- `∫ w |∇f|² < ∞`. -/
  memLp_grad : ∀ f ∈ mem, MemLp (grad f) 2 μ
  /-- Constants may be subtracted (constants are in `L²(w)`). -/
  sub_const_mem : ∀ f ∈ mem, ∀ c : ℝ, (fun x => f x - c) ∈ mem
  /-- Subtracting a constant does not change the gradient. -/
  grad_sub_const : ∀ f ∈ mem, ∀ c : ℝ, grad (fun x => f x - c) =ᵐ[μ] grad f

variable {μ : Measure X} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The energy `𝓔(f) = ½ ∫_{Ω₊} w |∇f|²`. -/
noncomputable def energy (T : TestClass μ V) (f : X → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ‖T.grad f x‖ ^ 2 ∂μ

/-- A cutoff bounded by one in absolute value, with an a.e. Leibniz rule on the test class. -/
structure LeibnizCutoff (T : TestClass μ V) (φ : X → ℝ) : Prop where
  abs_le_one : ∀ x, |φ x| ≤ 1
  mul_mem : ∀ u ∈ T.mem, (fun x => φ x * u x) ∈ T.mem
  grad_mul : ∀ u ∈ T.mem,
    T.grad (fun x => φ x * u x) =ᵐ[μ] fun x => φ x • T.grad u x + u x • T.grad φ x

/-- The geometric data of the gluing argument.

* `χ` is `0` on `A` and `1` off `A′`, with `|∇χ| ≤ 1` and `∇χ = 0` a.e. off `A′`;
* `ψ` is `0` on `{r ≤ R₁}` and `1` on `{r ≥ R₂}`, with `|∇ψ| ≤ 1/L`, `L = R₂ − R₁`, and
  `∇ψ = 0` a.e. on `{r ≥ R₂}` (`∇ψ = 0` a.e. on `{r ≤ R₁}` is not needed);
* the inner region `{r < R₂}` is covered by `A′ ∪ S`. -/
structure GluingGeometry (T : TestClass μ V) (A A' S : Set X) (r : X → ℝ) (R₁ R₂ : ℝ)
    (χ ψ : X → ℝ) : Prop where
  measurableSet_A' : MeasurableSet A'
  measurableSet_S : MeasurableSet S
  measurable_r : Measurable r
  R₁_lt_R₂ : R₁ < R₂
  cover : ∀ x, r x < R₂ → x ∈ A' ∨ x ∈ S
  χ_cutoff : LeibnizCutoff T χ
  χ_eq_zero : ∀ x ∈ A, χ x = 0
  χ_eq_one : ∀ x, x ∉ A' → χ x = 1
  grad_χ_le : ∀ᵐ x ∂μ, ‖T.grad χ x‖ ≤ 1
  grad_χ_supp : ∀ᵐ x ∂μ, x ∉ A' → T.grad χ x = 0
  ψ_cutoff : LeibnizCutoff T ψ
  ψ_eq_zero : ∀ x, r x ≤ R₁ → ψ x = 0
  ψ_eq_one : ∀ x, R₂ ≤ r x → ψ x = 1
  grad_ψ_le : ∀ᵐ x ∂μ, ‖T.grad ψ x‖ ≤ 1 / (R₂ - R₁)
  grad_ψ_supp : ∀ᵐ x ∂μ, R₂ ≤ r x → T.grad ψ x = 0

end Defs

section Elementary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end Elementary

section Variance

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

end Variance

section Core

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end Core

section Family

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end Family

end TwoCentre.TheoremR
