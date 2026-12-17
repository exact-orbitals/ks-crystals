import Common.Analysis.TwoCentreHardy1D
import Common.Analysis.TwoCentreGluing

/-! # Shared analysis lemmas: TwoCentreInnerHardy

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TwoCentre.InnerHardy

open TwoCentre.Hardy1D

section Rays

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Ray decomposition** of the measure `μ = w dx` restricted to `S = S₊` in polar coordinates
`x = Φ τ ϑ = c₊ + τ ϑ` about `c₊`. Fields:

* `polar`: the polar change of variables about `c₊` for the measure `w dx` on `S`, with each
  ray meeting `S` in the single interval `(K₁, τ_end(ϑ))` (`dx = τ² dτ dσ(ϑ)`);
* `ray_mem`, `ray_dist`: on almost every ray the points with `K₁ < τ < τ_end(ϑ)` lie in `S` and
  have `t = τ` (on the upper half-space `t = d₊`);
* `ray_ac`: a test vanishing on `A` (`= {t ≤ K₁}`) agrees a.e. on almost every ray
  with a function that is absolutely continuous on `[K₁, y]` for each `y < τ_end(ϑ)` and vanishes
  at `K₁` (the ACL property of `H¹_loc` in polar coordinates);
* `radial_le_grad`: on almost every ray the derivative of any such representative is bounded by
  the gradient norm, `|∂_τ v| ≤ |∇v|`.
-/
structure RayDecomposition (T : TwoCentre.TheoremR.TestClass μ V) (A S : Set X) (σ : Measure Θ)
    (Φ : ℝ → Θ → X) (K₁ : ℝ) (τend : Θ → ℝ) (w t : X → ℝ) : Prop where
  measurable_Φ : Measurable (Function.uncurry Φ)
  measurable_τend : Measurable τend
  measurable_w : Measurable w
  polar : ∀ f : X → ℝ≥0∞, Measurable f →
    ∫⁻ x in S, f x ∂μ =
      ∫⁻ ϑ, (∫⁻ τ in Ioo K₁ (τend ϑ), f (Φ τ ϑ) * ENNReal.ofReal (τ ^ 2 * w (Φ τ ϑ))) ∂σ
  ray_mem : ∀ᵐ ϑ ∂σ, ∀ τ ∈ Ioo K₁ (τend ϑ), Φ τ ϑ ∈ S
  ray_dist : ∀ᵐ ϑ ∂σ, ∀ τ ∈ Ioo K₁ (τend ϑ), t (Φ τ ϑ) = τ
  ray_ac : ∀ v ∈ T.mem, (∀ x ∈ A, v x = 0) → ∀ᵐ ϑ ∂σ, ∃ f : ℝ → ℝ, f K₁ = 0 ∧
    (∀ y ∈ Ioo K₁ (τend ϑ), AbsolutelyContinuousOnInterval f K₁ y) ∧
    ∀ᵐ τ, τ ∈ Ioo K₁ (τend ϑ) → f τ = v (Φ τ ϑ)
  radial_le_grad : ∀ v ∈ T.mem, (∀ x ∈ A, v x = 0) → ∀ᵐ ϑ ∂σ, ∀ f : ℝ → ℝ,
    (∀ y ∈ Ioo K₁ (τend ϑ), AbsolutelyContinuousOnInterval f K₁ y) →
    (∀ᵐ τ, τ ∈ Ioo K₁ (τend ϑ) → f τ = v (Φ τ ϑ)) →
    ∀ᵐ τ, τ ∈ Ioo K₁ (τend ϑ) → |deriv f τ| ≤ ‖T.grad v (Φ τ ϑ)‖

/-- The density bounds on `S`: `0.64 c_K² h(t)² ≤ n ≤ 2.61 c_K² h(t)²` and `n / 5 ≤ w ≤ n`.
Here `n` is the density, `w = n cos² θ` the weight of `μ`, `t` the
distance to the nearer nucleus and `h` the radial profile of (H4). -/
structure DensityBounds (S : Set X) (n w t : X → ℝ) (h : ℝ → ℝ) (cK : ℝ) : Prop where
  n_lower : ∀ x ∈ S, 0.64 * cK ^ 2 * h (t x) ^ 2 ≤ n x
  n_upper : ∀ x ∈ S, n x ≤ 2.61 * cK ^ 2 * h (t x) ^ 2
  w_lower : ∀ x ∈ S, n x / 5 ≤ w x
  w_upper : ∀ x ∈ S, w x ≤ n x

/-- The decay input (H4) on `(K₁, ∞)`: `h > 0`, differentiable, `−h'/h ≥ κ`. -/
structure DecayH4 (h : ℝ → ℝ) (κ K₁ : ℝ) : Prop where
  pos : ∀ τ, K₁ < τ → 0 < h τ
  differentiable : ∀ τ, K₁ < τ → DifferentiableAt ℝ h τ
  deriv_le : ∀ τ, K₁ < τ → deriv h τ ≤ -κ * h τ

namespace RayDecomposition

variable {T : TwoCentre.TheoremR.TestClass μ V} {A S : Set X} {σ : Measure Θ} {Φ : ℝ → Θ → X}
  {K₁ : ℝ} {τend : Θ → ℝ} {w t : X → ℝ}

end RayDecomposition

end Rays

end TwoCentre.InnerHardy
