module

public import Common.WeakGradient

/-! # Mollifiers that shrink to a point -/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff InnerProductSpace Convolution

@[expose] public noncomputable section

namespace CoulombSystems

open RealAnalysis.WeakGradient

/-- Mollifications converge to `f` almost everywhere along bumps whose outer radius tends to `0`
with bounded ratio `rOut / rIn` (Lebesgue differentiation). -/
theorem ae_tendsto_bump_conv {φ : ℕ → ContDiffBump (0 : R3)} {K : ℝ}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0))
    (hK : ∀ k, (φ k).rOut ≤ K * (φ k).rIn) {f : R3 → ℝ} (hf : LocallyIntegrable f vol3) :
    ∀ᵐ x ∂vol3, Tendsto (fun k => ((φ k).normed vol3 ⋆[lsmul ℝ ℝ, vol3] f) x) atTop
      (𝓝 (f x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ
    (Eventually.of_forall hK) hf

/-- A concrete admissible sequence of bumps: `rIn = 1/(k+2)`, `rOut = 2/(k+2)`. -/
theorem exists_bump_seq :
    ∃ φ : ℕ → ContDiffBump (0 : R3),
      Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) ∧ ∀ k, (φ k).rOut ≤ 2 * (φ k).rIn := by
  refine ⟨fun k => ⟨1 / ((k : ℝ) + 2), 2 / ((k : ℝ) + 2), by positivity, ?_⟩, ?_, ?_⟩
  · have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact div_lt_div_of_pos_right (by norm_num) this
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1 + 1))) atTop (𝓝 (2 * 0)) :=
      (h.comp (tendsto_add_atTop_nat 1)).const_mul 2 |>.congr (fun k => by simp)
    rw [mul_zero] at h2
    refine h2.congr (fun k => ?_)
    simp only
    rw [add_assoc]; norm_num; ring
  · intro k
    simp only
    rw [mul_one_div]

end CoulombSystems
