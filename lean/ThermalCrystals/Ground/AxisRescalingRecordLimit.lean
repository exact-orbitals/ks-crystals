module

public import ThermalCrystals.Ground.AxisBootstrapChartMass
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The record profiles preserve growth and unit maximum norm but lose their axis trace. -/

@[expose] public noncomputable section
open Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.AxisBootstrap

/-- Transfer of the growing-ball bound, zero axis, and nontriviality along
any locally uniform record subsequence. Only pointwise convergence of the
original axis profile is needed at this stage. -/
theorem record_limit_properties {d : ℕ} {u H : Chart d → ℂ} {T b : ℝ}
    {t c : ℕ → ℝ} (hb : 0 ≤ b) (ht : ∀ i, 0 < t i)
    (htlim : Tendsto t atTop (𝓝[>] 0))
    (hgrow : Tendsto (fun i => T/(t i)) atTop atTop)
    (hratio : Tendsto (fun i => (t i)^b/(c i)) atTop (𝓝 0))
    (hbound : ∀ i R, R ∈ Icc 1 (T/(t i)) → ∀ z ∈ closedBall (0 : Chart d) R,
      ‖(c i)⁻¹ • u (t i • z)‖ ≤ R^b)
    (hunit : ∀ i, ∃ z ∈ closedBall (0 : Chart d) 1, ‖(c i)⁻¹ • u (t i • z)‖ = 1)
    {pax : Dim 1 → ℂ}
    (haxis : ∀ y : Dim 1, Tendsto (fun s : ℝ => (s^b)⁻¹ • u (0,s • y))
      (𝓝[>] 0) (𝓝 (pax y)))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ R : ℝ, TendstoUniformlyOn (fun i z => (c (σ i))⁻¹ • u (t (σ i) • z))
      H atTop (closedBall (0 : Chart d) R)) :
    (∀ z : Chart d, ‖H z‖ ≤ (1+‖z‖)^b) ∧ (∀ y : Dim 1, H (0,y)=0) ∧ H ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    let R := max 1 ‖z‖
    have hz : z ∈ closedBall (0 : Chart d) R := mem_closedBall_zero_iff.mpr (le_max_right _ _)
    have hp := ((hlim R).tendsto_at hz).norm
    have htail := hσ.tendsto_atTop.eventually (hgrow.eventually_ge_atTop R)
    have hR0 : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
    have hR1 : R ≤ 1+‖z‖ := max_le (le_add_of_nonneg_right (norm_nonneg z)) (by linarith)
    have hr : ‖H z‖ ≤ R^b := le_of_tendsto hp
      (htail.mono fun i hi => hbound (σ i) R ⟨le_max_left _ _, hi⟩ z hz)
    exact hr.trans (Real.rpow_le_rpow hR0 hR1 hb)
  · intro y
    let z : Chart d := (0,y)
    have hz : z ∈ closedBall (0 : Chart d) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
    have hpt := (hlim ‖z‖).tendsto_at hz
    have ha := (haxis y).comp (htlim.comp hσ.tendsto_atTop)
    have hr := hratio.comp hσ.tendsto_atTop
    have hzero := hr.smul ha
    rw [zero_smul] at hzero
    have he (i : ℕ) :
        ((t (σ i))^b/(c (σ i))) • ((t (σ i))^b)⁻¹ • u (0,t (σ i) • y) =
          (c (σ i))⁻¹ • u (t (σ i) • z) := by
      rw [smul_smul]
      have ht' := (Real.rpow_pos_of_pos (ht (σ i)) b).ne'
      simp only [z, Prod.smul_mk, smul_zero, div_eq_mul_inv]
      rw [mul_comm ((t (σ i))^b), mul_assoc, mul_inv_cancel₀ ht', mul_one]
    exact tendsto_nhds_unique hpt (hzero.congr he)
  · intro hzero
    obtain ⟨i, hi⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hlim 1)) (1/2)
      (by norm_num : (0:ℝ)<1/2)).exists
    obtain ⟨z,hz,hm⟩ := hunit (σ i)
    have H := hi z hz
    rw [hzero, Pi.zero_apply, dist_zero_left, hm] at H
    norm_num at H

end ThermalCrystals.Ground.AxisBootstrap
