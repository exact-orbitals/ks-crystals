import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRows
import ThermalCrystals.Ground.TwoHoleTheoremMTensorTest
import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff

/-! # Matching local representatives and cutting a mixed jet on two balls -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity ShellRates

variable {n : ℕ} {L : ℝ}
local notation "P" => Space n × Phys

/-- Convert iterated almost-everywhere agreement to joint agreement
without any regularity premise on the raw representatives. -/
theorem joint_match {k : ℕ} {H : Type*} [NormedAddCommGroup H] {u v : Space n × Space k → H}
    (mu : MemLp u 2 volume) (mv : MemLp v 2 volume)
    (h : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure (Space k)),
      x ∈ ball 0 L → y ∈ ball 0 L → u (x,y) = v (x,y)) :
    u =ᵐ[volume.restrict (ball (0 : Space n × Space k) L)] v := by
  let a := mu.aestronglyMeasurable.mk u
  let b := mv.aestronglyMeasurable.mk v
  have ha : u =ᵐ[volume] a := mu.aestronglyMeasurable.ae_eq_mk
  have hb : v =ᵐ[volume] b := mv.aestronglyMeasurable.ae_eq_mk
  have ms : MeasurableSet {z : Space n × Space k | z ∈ ball 0 L → a z = b z} := by
    have eq : {z : Space n × Space k | z ∈ ball 0 L → a z = b z} =
        (ball (0 : Space n × Space k) L)ᶜ ∪ {z | a z = b z} := by
      ext z
      simp only [mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]
    rw [eq]
    exact measurableSet_ball.compl.union
      (mu.aestronglyMeasurable.stronglyMeasurable_mk.measurableSet_eq_fun mv.aestronglyMeasurable.stronglyMeasurable_mk)
  refine EventuallyEq.trans (ae_restrict_of_ae ha) (EventuallyEq.trans ?_ (ae_restrict_of_ae hb.symm))
  apply (ae_restrict_iff' measurableSet_ball).mpr
  rw [Measure.volume_eq_prod] at ha hb ⊢
  refine (Measure.ae_prod_iff_ae_ae ms).mpr ?_
  filter_upwards [h,Measure.ae_ae_of_ae_prod ha,Measure.ae_ae_of_ae_prod hb] with x hx ax bx
  filter_upwards [hx,ax,bx] with y hy ay by' inside
  have lt := mem_ball_zero_iff.mp inside
  exact ay.symm.trans ((hy (mem_ball_zero_iff.mpr ((norm_fst_le (x,y)).trans_lt lt))
    (mem_ball_zero_iff.mpr ((norm_snd_le (x,y)).trans_lt lt))).trans by')

def window (n : ℕ) (hL : 0 < L) : Test n :=
  let a : 0 < L/2 := by linarith
  let b : L/2 < 3*L/4 := by linarith
  ⟨twoHoleTheoremMTensor (radialCutoff a b) (radialCutoff a b),
    twoHoleTheoremMTensor_smooth (radialCutoff_contDiff a b) (radialCutoff_contDiff a b),
    twoHoleTheoremMTensor_compact (radialCutoff_hasCompactSupport a b)
      (radialCutoff_hasCompactSupport a b),fun _ _ => trivial⟩

theorem window_support (hL : 0 < L) :
    tsupport (⇑(window n hL)) ⊆ ball (0 : P) L := by
  have a : 0 < L/2 := by linarith
  have b : L/2 < 3*L/4 := by linarith
  have le : 3*L/4 < L := by linarith
  intro z h
  have e := twoHoleTheoremMTensor_tsupport (radialCutoff (n := n) a b)
    (radialCutoff (n := 3) a b) h
  have x := mem_closedBall_zero_iff.mp (radialCutoff_tsupport a b e.1)
  have y := mem_closedBall_zero_iff.mp (radialCutoff_tsupport a b e.2)
  exact mem_ball_zero_iff.mpr (by rw [Prod.norm_def]; exact (max_le x y).trans_lt le)

end ThermalCrystals.Ground.M1Tight
