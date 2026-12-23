module

public import ThermalCrystals.Ground.AxisRescalingRecordScale
public import ThermalCrystals.Ground.AxisBootstrapChartMass
public import Mathlib.Topology.ContinuousMap.Compact

/-! The radii where the unbounded normalized chart supremum sets a record. -/

@[expose] public noncomputable section
open Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The supremum norm on the centered closed chart ball. -/
def chartMaximum {d : ℕ} (u : Chart d → ℂ) (t : ℝ) : ℝ :=
  sSup ((fun z => ‖u z‖) '' closedBall 0 t)

theorem chartMaximum_attained {d : ℕ} {u : Chart d → ℂ} {T t : ℝ}
    (hu : ContinuousOn u (closedBall 0 T)) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∃ z ∈ closedBall (0 : Chart d) t, ‖u z‖ = chartMaximum u t ∧
      ∀ y ∈ closedBall (0 : Chart d) t, ‖u y‖ ≤ chartMaximum u t := by
  have nonempty : (closedBall (0 : Chart d) t).Nonempty := ⟨0, by simpa using ht⟩
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0 : Chart d) t).exists_isMaxOn nonempty
    (hu.norm.mono (closedBall_subset_closedBall htT))
  have greatest : IsGreatest ((fun z => ‖u z‖) '' closedBall (0 : Chart d) t) ‖u z‖ :=
    ⟨mem_image_of_mem _ hz, fun _ ⟨y, hy, he⟩ => he ▸ (isMaxOn_iff.mp hm y hy)⟩
  have eq := greatest.csSup_eq
  refine ⟨z, hz, eq.symm, fun y hy => ?_⟩
  exact (isMaxOn_iff.mp hm y hy).trans_eq eq.symm

private theorem chart_unit_dilation {d : ℕ} {T : ℝ}
    (p : Ioc (0:ℝ) T × closedBall (0 : Chart d) 1) : p.1.1 • p.2.1 ∈ closedBall 0 T := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1.le]
  exact (mul_le_of_le_one_right p.1.2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans p.1.2.2

/-- Continuity of the running maximum follows by taking the usual supremum
norm of the scaled restriction to the fixed compact unit ball. -/
theorem continuousOn_chartMaximum {d : ℕ} {u : Chart d → ℂ} {T : ℝ}
    (hu : ContinuousOn u (closedBall 0 T)) : ContinuousOn (chartMaximum u) (Ioc 0 T) := by
  let K := closedBall (0 : Chart d) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : Ioc (0:ℝ) T → C(K,ℂ) := fun a =>
    ⟨fun z => u (a.1 • z.1), hu.comp_continuous ((continuous_const : Continuous (fun _ : K => a.1)).smul
      (continuous_subtype_val : Continuous (fun z : K => (z : Chart d))))
      (fun z => chart_unit_dilation (a,z))⟩
  have hc : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ <|
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) chart_unit_dilation
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine hc.norm.congr ?_
  intro a
  obtain ⟨z, hz, hzm, hm⟩ := chartMaximum_attained hu a.2.1.le a.2.2
  have hz' : a.1⁻¹ • z ∈ K := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr a.2.1.le)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
      (inv_nonneg.mpr a.2.1.le)).trans_eq (inv_mul_cancel₀ a.2.1.ne')
  have hscaled : a.1 • (a.1⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ a.2.1.ne', one_smul]
  change ‖f a‖ = chartMaximum u a.1
  apply le_antisymm
  · apply (ContinuousMap.norm_le (f a) (norm_nonneg (u z) |>.trans_eq hzm)).mpr
    intro x
    apply hm
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg a.2.1.le]
    exact mul_le_of_le_one_right a.2.1.le (mem_closedBall_zero_iff.mp x.2)
  · have H := (f a).norm_coe_le_norm ⟨_, hz'⟩
    change ‖u (a.1 • (a.1⁻¹ • z))‖ ≤ ‖f a‖ at H
    rwa [hscaled, hzm] at H

/-- Profiles normalized at the point of the maximum, with a growing domain and
the point with value of modulus one that contradicts a zero-axis harmonic limit. -/
theorem exists_chartMaximum_record_sequence {d : ℕ} {u : Chart d → ℂ} {T b : ℝ}
    (hT : 0 < T) (hu : ContinuousOn u (closedBall 0 T))
    (hunbounded : ∀ B : ℝ, ∃ s ∈ Ioc 0 T, B < chartMaximum u s/s^b) :
    ∃ t : ℕ → ℝ, (∀ i, t i ∈ Ioc (0:ℝ) T) ∧ Tendsto t atTop (𝓝[>] 0) ∧
      Tendsto (fun i => T/(t i)) atTop atTop ∧
      Tendsto (fun i => (t i)^b/chartMaximum u (t i)) atTop (𝓝 0) ∧
      (∀ i, 0 < chartMaximum u (t i) ∧ (t i)^b ≤ chartMaximum u (t i)) ∧
      (∀ i R, R ∈ Icc 1 (T/(t i)) → ∀ z ∈ closedBall (0 : Chart d) R,
        ‖(chartMaximum u (t i))⁻¹ • u (t i • z)‖ ≤ R^b) ∧
      ∀ i, ∃ z ∈ closedBall (0 : Chart d) 1,
        ‖(chartMaximum u (t i))⁻¹ • u (t i • z)‖ = 1 := by
  have hrecord (i : ℕ) := exists_record_scale hT (continuousOn_chartMaximum hu)
    hunbounded (inv_pos.mpr (show (0:ℝ)<(i:ℝ)+1 by positivity)) ((i:ℝ)+1)
  choose t ht hsmall hlarge hwide using hrecord
  have ht0 (i : ℕ) := (ht i).1
  have hp (i : ℕ) : 0 < (t i)^b := Real.rpow_pos_of_pos (ht0 i) b
  have hm (i : ℕ) : (t i)^b ≤ chartMaximum u (t i) := by
    have hi := (lt_div_iff₀ (hp i)).mp (hlarge i)
    have hmul : (t i)^b ≤ ((i:ℝ)+1)*(t i)^b :=
      le_mul_of_one_le_left (hp i).le (le_add_of_nonneg_left (Nat.cast_nonneg i))
    exact hmul.trans hi.le
  have hc0 (i : ℕ) : 0 < chartMaximum u (t i) := (hp i).trans_le (hm i)
  have hn : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have htn : Tendsto t atTop (𝓝 (0:ℝ)) :=
    squeeze_zero (fun i => (ht0 i).le) (fun i => (hsmall i).le) hn.inv_tendsto_atTop
  have htt : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htn, .of_forall ht0⟩
  have hdiv : Tendsto (fun i => T/(t i)) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using (tendsto_inv_nhdsGT_zero.comp htt).const_mul_atTop hT
  have hratio : Tendsto (fun i => (t i)^b/chartMaximum u (t i)) atTop (𝓝 0) := by
    have hk : Tendsto (fun i => chartMaximum u (t i)/(t i)^b) atTop atTop :=
      tendsto_atTop_mono (fun i => (hlarge i).le) hn
    apply hk.inv_tendsto_atTop.congr
    intro i
    change (chartMaximum u (t i)/(t i)^b)⁻¹ = _
    rw [inv_div]
  refine ⟨t, ht, htt, hdiv, hratio, fun i => ⟨hc0 i, hm i⟩, ?_, ?_⟩
  · intro i R hR z hz
    have hR₀ : 0 ≤ R := zero_le_one.trans hR.1
    have hT' : R*(t i) ≤ T := (le_div_iff₀ (ht0 i)).mp hR.2
    obtain ⟨_, _, _, hb⟩ := chartMaximum_attained hu (mul_nonneg hR₀ (ht0 i).le) hT'
    have hzz : t i • z ∈ closedBall 0 (R*(t i)) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ht0 i).le, mul_comm R]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (ht0 i).le
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc0 i).le)]
    calc
      _ ≤ (chartMaximum u (t i))⁻¹ * chartMaximum u (R*(t i)) :=
        mul_le_mul_of_nonneg_left (hb _ hzz) (inv_nonneg.mpr (hc0 i).le)
      _ ≤ (chartMaximum u (t i))⁻¹ * (R^b*chartMaximum u (t i)) :=
        mul_le_mul_of_nonneg_left (hwide i R hR) (inv_nonneg.mpr (hc0 i).le)
      _ = _ := by rw [mul_comm (R^b), ← mul_assoc, inv_mul_cancel₀ (hc0 i).ne', one_mul]
  · intro i
    obtain ⟨z, hz, hzm, _⟩ := chartMaximum_attained hu (ht0 i).le (ht i).2
    have hz' : (t i)⁻¹ • z ∈ closedBall (0 : Chart d) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht0 i).le)]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
        (inv_nonneg.mpr (ht0 i).le)).trans_eq (inv_mul_cancel₀ (ht0 i).ne')
    refine ⟨_, hz', ?_⟩
    rw [smul_smul (t i), mul_inv_cancel₀ (ht0 i).ne', one_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hc0 i).le), hzm, inv_mul_cancel₀ (hc0 i).ne']

end ThermalCrystals.Ground.AxisBootstrap
