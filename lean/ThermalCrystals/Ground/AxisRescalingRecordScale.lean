module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact

/-! Select a large normalized radius with growth control on all larger radii. -/

@[expose] public noncomputable section
open Set Filter
namespace ThermalCrystals.Ground.AxisBootstrap

/-- Select a radius where the normalized maximum bounds every larger radius up to the fixed upper
scale. This permits a global polynomial-growth limit. -/
theorem exists_record_scale {m : ℝ → ℝ} {T b : ℝ} (hT : 0 < T)
    (hm : ContinuousOn m (Ioc 0 T))
    (unbounded : ∀ B : ℝ, ∃ s ∈ Ioc 0 T, B < m s / s^b)
    {η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∃ t ∈ Ioc 0 T, t < η ∧ B < m t / t^b ∧
      ∀ R ∈ Icc 1 (T/t), m (R*t) ≤ R^b * m t := by
  let a := min η T
  let q (s : ℝ) := m s / s^b
  have ha : 0 < a := lt_min hη hT
  have haT : a ≤ T := min_le_right _ _
  have hc : ContinuousOn q (Ioc 0 T) := by
    apply hm.div (continuousOn_id.rpow_const ?_) ?_
    · intro x hx
      exact Or.inl hx.1.ne'
    · intro x hx
      exact (Real.rpow_pos_of_pos hx.1 _).ne'
  have hcont {s : ℝ} (hs : 0 < s) : ContinuousOn q (Icc s T) :=
    hc.mono fun _ hx => ⟨hs.trans_le hx.1, hx.2⟩
  obtain ⟨x, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr haT) (hcont ha)
  obtain ⟨s, hs, hlarge⟩ := unbounded (max B (q x))
  change max B (q x) < q s at hlarge
  obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hs.2) (hcont hs.1)
  have hst : q s ≤ q t := isMaxOn_iff.mp htmax s ⟨le_rfl, hs.2⟩
  have hxt : q x < q t := (le_max_right B (q x)).trans_lt (hlarge.trans_le hst)
  have hta : t < a := by
    by_contra! h
    exact (not_lt_of_ge (isMaxOn_iff.mp hxmax t ⟨h, ht.2⟩)) hxt
  have ht0 : 0 < t := hs.1.trans_le ht.1
  refine ⟨t, ⟨ht0, ht.2⟩, hta.trans_le (min_le_left _ _),
    (le_max_left B (q x)).trans_lt (hlarge.trans_le hst), ?_⟩
  intro R hR
  have hRt : R*t ∈ Icc s T := ⟨ht.1.trans (by nlinarith [hR.1, ht0.le]),
    (le_div_iff₀ ht0).mp hR.2⟩
  have hval := isMaxOn_iff.mp htmax (R*t) hRt
  have hR0 : 0 ≤ R := zero_le_one.trans hR.1
  change m (R*t) / (R*t)^b ≤ m t / t^b at hval
  rw [Real.mul_rpow hR0 ht0.le] at hval
  have hRpow : 0 < R^b := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR.1) _
  have htpow : 0 < t^b := Real.rpow_pos_of_pos ht0 _
  calc
    m (R*t) ≤ (m t / t^b) * (R^b*t^b) := (div_le_iff₀ (mul_pos hRpow htpow)).mp hval
    _ = R^b * m t := by field_simp

end ThermalCrystals.Ground.AxisBootstrap
