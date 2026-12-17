import ThermalCrystals.Ground.LiftChartCutoff

/-! # Fixed local cutoffs for the first physical graph derivative -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
variable {n : ℕ}

/-- Smooth spatial cutoff with a neighbourhood plateau. -/
theorem firstLift_cut (n : ℕ) {r R : ℝ} (hr : 0 < r) (gap : r < R) :
    ∃ χ : Cutoff n, tsupport χ ⊆ ball 0 R ∧ (∀ x, |χ x| ≤ 1) ∧
      ∀ x ∈ ball (0 : Space n) r, ⇑χ =ᶠ[𝓝 x] fun _ => 1 := by
  let b : ContDiffBump (0 : Space n) := ⟨r,(r+R)/2,hr,by linarith⟩
  let χ : Cutoff n := ⟨b,b.contDiff,b.hasCompactSupport,fun _ _ => trivial⟩
  refine ⟨χ,?_,?_,fun _ hx => b.eventuallyEq_one_of_mem_ball hx⟩
  · change tsupport (⇑b) ⊆ ball (0 : Space n) R
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by change (r+R)/2 < R; linarith)
  · intro x
    change |b x| ≤ 1
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one

theorem firstLift_cut_support (χ : Cutoff n) (i : Fin n) :
    tsupport (cutDeriv i χ) ⊆ tsupport χ :=
  tsupport_fderiv_apply_subset (f := χ) ℝ (EuclideanSpace.single i (1:ℝ))

end ThermalCrystals.Ground.LiftRegularity
