import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff

/-! The forward shift and the two reverse tests use one cutoff.
It vanishes from 31b/32 onward and is identically one through 15b/16. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ConormalInteriorStep

structure PhysicalPairCut (b : ℝ) where
  η : Phys → ℝ
  sm : ContDiff ℝ ∞ η
  cp : HasCompactSupport η
  unit : ∀ y, |η y| ≤ 1
  off : ∀ y ∉ ball (0:Phys) b, η y = 0
  flat : EqOn η (fun _ => 1) (closedBall (0:Phys) (15*b/16))
  half : EqOn η (fun _ => 1) (ball (0:Phys) (b/2))
  inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0

theorem physical_pair_cut {b : ℝ} (hb : 0 < b) : Nonempty (PhysicalPairCut b) := by
  let a := 15*b/16
  let r := 31*b/32
  have ha : 0 < a := by unfold a; positivity
  have ar : a < r := by unfold a r; linarith
  let η := fun y : Phys => variableRadialCut a r ‖y‖
  have eq : η = Interior.radialCutoff (0:Phys) a r := by
    funext y
    simp only [η, variableRadialCut, Interior.radialCutoff, dist_zero_right]
    rw [add_comm a r]
  have spec := Interior.radialCutoff_spec (0:Phys) ha ar
  have inner : ∀ y ∉ ball (0:Phys) r, η y = 0 := by
    intro y hy
    exact variableRadialCut_outer ar (le_of_not_gt fun lt => hy (mem_ball_zero_iff.mpr lt))
  have flat : EqOn η (fun _ => 1) (closedBall (0:Phys) a) :=
    fun _ hy => variableRadialCut_core ar (mem_closedBall_zero_iff.mp hy)
  refine ⟨⟨η, eq.symm ▸ spec.1.1, eq.symm ▸ spec.1.2.1, ?_, ?_, flat, ?_, inner⟩⟩
  · intro y
    have pos : 0 ≤ η y := Real.smoothTransition.nonneg _
    rw [abs_of_nonneg pos]
    exact Real.smoothTransition.le_one _
  · intro y hy
    exact inner y fun lt => hy (ball_subset_ball (by unfold r; linarith : r ≤ b) lt)
  · intro y hy
    exact flat (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hy).le.trans
      (by unfold a; linarith : b/2 ≤ a)))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
