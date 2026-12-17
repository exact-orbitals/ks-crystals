import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.ShortMass

/-! The two rows and the measured displacement bound the unprojected forcing in L². -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap
open private two_norm_bound from ThermalCrystals.Ground.ShortMass

/-- The same displacement budget controls all finite forcing terms on the retained ball. -/
theorem forcing_l2 {d : ℕ} {L : ℝ} {B : ℝ≥0∞} {θ : ℕ → ℕ}
    (r w : Row d L) (C : ℂ) (D : ℕ → Chart d → ℂ) (hB : B ≠ ⊤)
    (control : ∀ n, AEStronglyMeasurable (D n) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball 0 L, ‖D n z‖ₑ ^ 2) ≤ B) :
    let f := fun n z => C * r.u (θ n) z - w.u (θ n) z - D n z
    ∃ hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)),
      ∃ K : ℝ, ∀ n, ‖(hf n).toLp (f n)‖ ≤ K := by
  intro f
  let μ := (volume : Measure (Chart d)).restrict (ball 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let p := fun n z => C * r.u (θ n) z - w.u (θ n) z
  let M := ‖C‖ * r.B + w.B
  let A := eLpNorm (fun _ : Chart d => M) 2 μ + B ^ (1/2 : ℝ)
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨(memLp_const (μ := μ) (p := 2) M).eLpNorm_ne_top,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB⟩
  have bound (n : ℕ) : eLpNorm (f n) 2 μ ≤ A := by
    have hc : ContinuousOn (fun _ : Chart d => C) (closedBall 0 L) := continuousOn_const
    have ct : ContinuousOn (p n) (ball 0 L) :=
      ((hc.mul (r.equi.continuousOn (θ n))).sub
        (w.equi.continuousOn (θ n))).mono ball_subset_closedBall
    have bp : eLpNorm (p n) 2 μ ≤ eLpNorm (fun _ : Chart d => M) 2 μ := by
      refine eLpNorm_mono_ae_real (ct.aestronglyMeasurable measurableSet_ball) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have h := ball_subset_closedBall hz
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (r.bound _ z h) (norm_nonneg _)))
        (w.bound _ z h))
    change eLpNorm (p n - D n) 2 μ ≤ A
    calc
      _ ≤ eLpNorm (p n) 2 μ + eLpNorm (D n) 2 μ := eLpNorm_sub_le one_le_two
      _ ≤ A := add_le_add bp (two_norm_bound (control n).1 (control n).2)
  have hf (n : ℕ) : MemLp (f n) 2 μ := (bound n).trans_lt hA.lt_top
  refine ⟨hf,A.toReal,fun n => ?_⟩
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono hA (bound n)

end ThermalCrystals.Ground.JOrigin
