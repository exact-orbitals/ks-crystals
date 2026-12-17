import Mathlib.Analysis.SpecificLimits.Normed

/-! # Strict and critical dyadic summation with a vanishing error -/

noncomputable section
open Filter Metric
open scoped Topology
namespace ThermalCrystals.Ground.AxisBootstrap

/-- Below the expansion degree, summing the jet differences gives a fixed limit,
with a little-o tail at the original geometric rate. -/
theorem geometric_jet_limit {E : Type*} [PseudoMetricSpace E] [CompleteSpace E] (x : ℕ → E)
    {r : ℝ} (hr : 0<r) (hr1 : r<1)
    (delta : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, dist (x n) (x (n+1)) ≤ ε*r^n) :
    ∃ v : E, Tendsto x atTop (𝓝 v) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, dist (x n) v ≤ ε*r^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (delta 1 zero_lt_one)
  have hstep (j : ℕ) : dist (x (j+N)) (x ((j+1)+N)) ≤ r^N*r^j := by
    simpa only [show (j+1)+N=j+N+1 by omega,pow_add,one_mul,mul_one,mul_comm] using hN (j+N) (by omega)
  obtain ⟨v,hv'⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric
    (f := fun j => x (j+N)) r (r^N) hr1 hstep)
  have hv := (tendsto_add_atTop_iff_nat N).mp hv'
  refine ⟨v,hv,fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (delta (ε*(1-r)) (mul_pos hε (sub_pos.mpr hr1)))
  apply eventually_atTop.mpr
  refine ⟨M,fun n hn => ?_⟩
  have hs (j : ℕ) : dist (x (j+n)) (x ((j+1)+n)) ≤ (ε*(1-r)*r^n)*r^j := by
    convert hM (j+n) (by omega) using 1
    · congr 2
      omega
    · rw [pow_add]; ring
  have lim := (tendsto_add_atTop_iff_nat n).mpr hv
  have H := dist_le_of_le_geometric_of_tendsto₀ (f := fun j => x (j+n)) r _ hr1 hs lim
  rw [zero_add] at H
  apply H.trans_eq
  field_simp [(sub_pos.mpr hr1).ne']

/-- Above the expansion degree, nested spatial suprema satisfy a strict scalar
contraction. A vanishing additive error gives a vanishing normalized supremum. -/
theorem geometric_contraction {A e : ℕ → ℝ} {r : ℝ} (hr : 0≤r) (hr1 : r<1)
    (hA : ∀ n, 0≤A n) (he : Tendsto e atTop (𝓝 0))
    (step : ∀ᶠ n in atTop, A (n+1) ≤ r*A n + e n) : Tendsto A atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have small := he.eventually_lt_const (show (0:ℝ)<(1-r)*(ε/2) by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (step.and small)
  have upper (j : ℕ) : A (N+j) ≤ ε/2+r^j*A N := by
    induction j with
    | zero => simp; linarith
    | succ j ih =>
      have h := hN (N+j) (by omega)
      have hi := mul_le_mul_of_nonneg_left ih hr
      rw [pow_succ]
      change A ((N+j)+1) ≤ _
      linarith
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (A N)
  rw [zero_mul] at decay
  obtain ⟨M,hM⟩ := eventually_atTop.mp (decay.eventually_lt_const (show (0:ℝ)<ε/2 by positivity))
  refine eventually_atTop.mpr ⟨N+M,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N≤n by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hA _)]
  linarith [upper j, hM j (by omega)]

end ThermalCrystals.Ground.AxisBootstrap
