import ThermalCrystals.Ground.TheoremJTestedScalar
import ThermalCrystals.Ground.TheoremJSecondTraceStatements
import ThermalCrystals.Ground.TheoremJScalarGainParts
import ThermalCrystals.Ground.TheoremJProducer
import ThermalCrystals.Ground.TheoremJPhysical
import ThermalCrystals.Ground.TheoremJRowSplitStatements
import ThermalCrystals.Ground.TheoremJRadialTransfer
import ThermalCrystals.Ground.TheoremJCuspDataLeafStatements
import ThermalCrystals.Ground.TheoremJCuspRadialTests

/-!
# Theorem J (R-cusp): assembly

-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {p_R : (_ : M.Site) × (Fin 3 → ℤ)}
  {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3} {δ δ₀ s₁ : ℝ}
  {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear} {r_obs : ℝ}

end

/-- A derivative with a ½-Hölder modulus on an open ball gives `C¹` there. -/
theorem contDiffOn_one_of_hasFDerivAt_holder {f : Phys → ℂ} {D : Phys → Phys →L[ℝ] ℂ}
    {R Mh : ℝ} (hD : ∀ x ∈ ball (0 : Phys) R, HasFDerivAt f (D x) x)
    (hH : ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R, ‖D x - D y‖ ≤ Mh * Real.sqrt ‖x - y‖) :
    ContDiffOn ℝ 1 f (ball 0 R) := by
  have hDc : ContinuousOn D (ball 0 R) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hM : 0 < |Mh| + 1 := by positivity
    refine ⟨(ε / (|Mh| + 1)) ^ 2, by positivity, fun y hy hxy => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    have h1 := hH y hy x hx
    have h2 : Real.sqrt ‖y - x‖ < ε / (|Mh| + 1) := by
      rw [show ε / (|Mh| + 1) = Real.sqrt ((ε / (|Mh| + 1)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_lt_sqrt (norm_nonneg _) hxy
    calc ‖D y - D x‖ ≤ Mh * Real.sqrt ‖y - x‖ := h1
      _ ≤ (|Mh| + 1) * Real.sqrt ‖y - x‖ :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
            (Real.sqrt_nonneg _)
      _ < (|Mh| + 1) * (ε / (|Mh| + 1)) := mul_lt_mul_of_pos_left h2 hM
      _ = ε := by field_simp
  have hdiff : DifferentiableOn ℝ f (ball 0 R) := fun x hx =>
    (hD x hx).differentiableAt.differentiableWithinAt
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨hdiff, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hDc.congr fun x hx => (hD x hx).fderiv

end ThermalCrystals.Ground
