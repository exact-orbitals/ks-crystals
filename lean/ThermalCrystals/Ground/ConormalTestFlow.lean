module

public import ThermalCrystals.Ground.ConormalWeak
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating transported tests against a locally integrable column -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.ColumnRegularity

/-- A compactly supported test transported by a smooth chart flow can be differentiated
against a merely locally integrable column. Only the scalar derivatives must be
uniformly supported in a bounded set and bounded for small times. -/
theorem local_testFlow_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {u : Phys → H} (hu : LocallyIntegrable u (volume : Measure Phys))
    (F dF : ℝ → Phys → ℝ)
    (hF : ∀ t, Continuous (F t)) (hc : HasCompactSupport (F 0)) (hdF : Continuous (dF 0))
    (hd : ∀ x t, HasDerivAt (fun s => F s x) (dF t x) t)
    (R C : ℝ) (hb : ∀ x t, t ∈ Ioo (-1:ℝ) 1 →
      |dF t x| ≤ (closedBall (0:Phys) R).indicator (fun _ => C) x) :
    HasDerivAt (fun t : ℝ => ∫ x, F t x • u x) (∫ x, dF 0 x • u x) 0 := by
  let μ : Measure Phys := volume
  let s := closedBall (0:Phys) R
  let G := s.indicator (fun x : Phys => C*‖u x‖)
  have hi₀ : IntegrableOn u s μ := hu.integrableOn_isCompact (isCompact_closedBall _ _)
  have hi : Integrable G μ := (integrable_indicator_iff measurableSet_closedBall).mpr (hi₀.norm.const_mul C)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => F t x • u x) μ :=
    (hF t).aestronglyMeasurable.smul hu.aestronglyMeasurable
  have h₀ : Integrable (fun x => F 0 x • u x) μ := hu.integrable_smul_left_of_hasCompactSupport (hF 0) hc
  have hdm : AEStronglyMeasurable (fun x => dF 0 x • u x) μ :=
    hdF.aestronglyMeasurable.smul hu.aestronglyMeasurable
  have bound (x : Phys) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : ‖dF t x • u x‖ ≤ G x := by
    rw [norm_smul,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right (hb x t ht) (norm_nonneg (u x))
    change |dF t x| *‖u x‖ ≤ s.indicator (fun _ => C) x*‖u x‖ at h
    by_cases hx : x ∈ s <;> simpa [G,hx] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => F t x • u x) (F' := fun t x => dF t x • u x) (s := Ioo (-1:ℝ) 1)
    (Ioo_mem_nhds (by norm_num) (by norm_num)) (.of_forall hm) h₀ hdm (.of_forall bound) hi
    (.of_forall fun x t _ => (hd x t).smul_const (u x))).2

end ThermalCrystals.Ground.ColumnRegularity
