import Common.Analysis.ProbeHydrogen

/-! # Shared analysis lemmas: RegSet

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

noncomputable section

namespace CoulombSystems

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- The borderline radial power `‖x‖⁻³` is not integrable on any ball centered at the origin. -/
theorem not_integrableOn_norm_neg_three_ball {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun x : R3 => ‖x‖ ^ (-3 : ℝ)) (Metric.ball 0 r) vol3 := by
  intro h
  have hradial := (integrableOn_fun_norm_addHaar (volume : Measure R3)
    (f := fun y : ℝ => y ^ (-3 : ℝ)) (r := r)).mp h
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hradial
  have hone : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo 0 r) := by
    refine hradial.congr_fun (fun y hy => ?_) measurableSet_Ioo
    norm_num only [Nat.reduceSub]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy.1]
    norm_num
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hr).mp hone
  linarith

end CoulombSystems
