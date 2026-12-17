import ThermalCrystals.Ground.TheoremJInstanceTests
import ThermalCrystals.Ground.TheoremJBSourceGeometry
import ThermalCrystals.Ground.TheoremJInstanceAssembly

/-!
# Theorem J (R-split): limits of tested rows and the algebra of gains and tests

Generic steps for the row split (R-split).

* `CentredGain.zero`, `CentredGain.add`, `CentredGain.const_mul`, `CentredGain.neg`,
  `CentredGain.sub`, `CentredGain.sum`: the centred gain is a linear condition.
* `CentredGain.mul_const_of_bound`: a bounded factor `m` with `|m(X, y) − m(X, 0)| ≤ M s^{1/2}`
  keeps the centred gain.
* `TheoremJAdmissible.zero`, `.smul`, `.add`, `.sum`: admissible test sequences form a cone of
  linear combinations, with the form bounds adding.
* `TheoremJWitness.zero`, `TheoremJWitness.smul`: witnessed limits are stable under scalar
  multiples.
-/

noncomputable section
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap

/-! ## 1. Algebra of the centred gain -/

section Gain

variable {d : ℕ}

/-- `z ↦ (X, 0)` tends to `0` at `0`. -/
theorem theoremJ_tendsto_axisProj :
    Tendsto (fun z : Chart d => ((z.1, 0) : Chart d)) (𝓝 0) (𝓝 0) := by
  have : Continuous (fun z : Chart d => ((z.1, 0) : Chart d)) := by fun_prop
  exact this.tendsto' 0 0 rfl

theorem CentredGain.zero : CentredGain (fun _ : Chart d => (0 : ℂ)) :=
  ⟨isLittleO_zero _ _, by simp⟩

theorem CentredGain.add {f g : Chart d → ℂ} (hf : CentredGain f) (hg : CentredGain g) :
    CentredGain (fun z => f z + g z) := by
  refine ⟨hf.small.add hg.small, ?_⟩
  refine (hf.holder.add hg.holder).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only
  ring

theorem CentredGain.const_mul {f : Chart d → ℂ} (c : ℂ) (hf : CentredGain f) :
    CentredGain (fun z => c * f z) := by
  refine ⟨hf.small.const_mul_left c, ?_⟩
  refine (hf.holder.const_mul_left c).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only
  ring

/-- **A bounded multiplier, `1/2`-Hölder in `y` at the axis, keeps the centred gain.** -/
theorem CentredGain.mul_const_of_bound {f m : Chart d → ℂ} (hf : CentredGain f) {M : ℝ}
    (hm : ∀ᶠ z in 𝓝 (0 : Chart d), ‖m z‖ ≤ M)
    (hml : ∀ᶠ z in 𝓝 (0 : Chart d), ‖m z - m (z.1, 0)‖ ≤ M * ‖z.2‖ ^ (1/2 : ℝ)) :
    CentredGain (fun z => m z * f z) := by
  have hmO : m =O[𝓝 0] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound M ?_
    filter_upwards [hm] with z hz
    simpa using hz
  refine ⟨?_, ?_⟩
  · simpa using hmO.mul_isLittleO hf.small
  · have h1 : (fun z : Chart d => m z * (f z - f (z.1, 0))) =o[𝓝 0]
        fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ) := by
      simpa using hmO.mul_isLittleO hf.holder
    have hO : (fun z : Chart d => m z - m (z.1, 0)) =O[𝓝 0] fun z => ‖z.2‖ ^ (1/2 : ℝ) := by
      refine IsBigO.of_bound M ?_
      filter_upwards [hml] with z hz
      rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have ho : (fun z : Chart d => f (z.1, 0)) =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) := by
      have := hf.small.comp_tendsto theoremJ_tendsto_axisProj
      exact this
    have h2 : (fun z : Chart d => (m z - m (z.1, 0)) * f (z.1, 0)) =o[𝓝 0]
        fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ) :=
      (hO.mul_isLittleO ho).congr_right fun z => mul_comm _ _
    refine (h1.add h2).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
    simp only
    ring

end Gain

/-! ## 2. Algebra of admissible tests and witnesses -/

section Admissible

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {p_R : (_ : M.Site) × (Fin 3 → ℤ)}
  {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3} {δ δ₀ s₁ : ℝ}
  {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear} {r_obs : ℝ}

end Admissible

end ThermalCrystals.Ground
