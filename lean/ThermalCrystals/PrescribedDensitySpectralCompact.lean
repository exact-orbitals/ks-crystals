module

public import ThermalCrystals.WeakCompact
public import Mathlib.MeasureTheory.Function.Holder

/-! A map on `L²` that is continuous for weak convergence of bounded sequences is continuous and
maps balls to compact sets. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
local notation "V" => Lp ℝ 2 μcell
variable {Y : Type*} [MetricSpace Y]

/-- `A` is continuous along weakly convergent bounded sequences. -/
def BoundedWeakPassage (A : V → Y) : Prop :=
  ∀ {W : ℝ}, 0 ≤ W → ∀ {v : V} {vs : ℕ → V},
    (∀ n, ‖vs n‖ ≤ W) → ‖v‖ ≤ W →
    (∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) → Tendsto (fun n => A (vs n)) atTop (𝓝 (A v))

theorem enorm_le_of_norm_le {u : V} {W : ℝ} (h : ‖u‖ ≤ W) :
    eLpNorm (u : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal W := by
  rw [←ofReal_lpNorm (Lp.memLp u)]
  exact ENNReal.ofReal_le_ofReal h

private theorem weak_of_norm {vs : ℕ → V} {v : V} (lim : Tendsto vs atTop (𝓝 v))
    (f : Cell → ℝ) (hf : MemLp f 2 μcell) :
    Tendsto (fun n => ∫ x, vs n x*f x ∂μcell) atTop (𝓝 (∫ x, v x*f x ∂μcell)) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let I := (B.lpPairing μcell 2 2).flip (hf.toLp f)
  have eq (u : V) : I u = ∫ x, u x*f x ∂μcell := by
    rw [show I u = ∫ x, B (u x) ((hf.toLp f) x) ∂μcell from B.lpPairing_eq_integral u (hf.toLp f)]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp [hx,B])
  simpa only [←eq,Function.comp_apply,Function.comp_def] using (I.continuous.tendsto v).comp lim

theorem continuous_of_boundedWeakPassage {A : V → Y} (hA : BoundedWeakPassage A) :
    Continuous A := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro vs lim
  obtain ⟨W,hW⟩ := (Metric.isBounded_range_of_tendsto vs lim).exists_norm_le
  exact hA ((norm_nonneg v).trans (le_max_right _ _))
    (fun n => (hW _ (mem_range_self n)).trans (le_max_left _ _)) (le_max_right _ _) (weak_of_norm lim)

theorem compact_ball_image_of_boundedWeakPassage {A : V → Y} (hA : BoundedWeakPassage A)
    {W : ℝ} (hW : 0 ≤ W) : IsCompact (A '' Metric.closedBall 0 W) := by
  apply IsSeqCompact.isCompact
  intro ys hy
  choose vs hv he using hy
  have hb n : ‖vs n‖ ≤ W := by simpa using (hv n)
  obtain ⟨σ,g,hσ,hm,hg,hweak⟩ := weak_subseq (r:=2) (by norm_num)
    (f:=fun n x => vs n x) (by simpa using fun n => Lp.memLp (vs n))
    (by simpa using fun n => enorm_le_of_norm_le (hb n))
  have hg2 : MemLp g 2 μcell := by simpa using hm
  let v := hg2.toLp g
  have bg : ‖v‖ ≤ W := by
    have e : eLpNorm g 2 μcell ≤ ENNReal.ofReal W := by simpa using hg
    rw [←ofReal_lpNorm hg2, ENNReal.ofReal_le_ofReal_iff hW] at e
    simpa only [v,Lp.norm_toLp,toReal_eLpNorm] using e
  have hw (f : Cell → ℝ) (hf : MemLp f 2 μcell) : Tendsto (fun n => ∫ x, vs (σ n) x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell)) := by
    have eq : (∫ x, v x*f x ∂μcell) = ∫ x, g x*f x ∂μcell :=
      integral_congr_ae (hg2.coeFn_toLp.mono fun x hx => congrArg (·*f x) hx)
    rw [eq]
    exact hweak f (by norm_num; exact hf)
  refine ⟨A v, ⟨v,by simpa using bg,rfl⟩,σ,hσ,?_⟩
  exact (hA hW (fun n => hb (σ n)) bg hw).congr fun n => he (σ n)

end ThermalCrystals.PrescribedDensity
