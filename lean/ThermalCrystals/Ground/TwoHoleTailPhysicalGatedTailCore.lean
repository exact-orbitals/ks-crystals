import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedTransport
import ThermalCrystals.Ground.GenericAngularSupportedFibre

/-! Agreement of gated kinetic columns on the two closed core balls
passes to their x-angular tails. No inverse of the gate is used. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 μ

private theorem core_tail_operator (T : K →L[ℂ] K) (s : ℝ) :
    ∃ J : H →L[ℂ] H, ∀ u v : H, J u = J v ↔
      ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) s → T (u y) = T (v y) := by
  let Y := closedBall (0:Phys) s
  let ψ := Y.indicator (fun _ : Phys => (1:ℂ))
  have m : MemLp ψ ∞ μ := by
    apply memLp_top_of_bound (measurable_const.indicator
      (show MeasurableSet Y from measurableSet_closedBall)).aestronglyMeasurable 1
    filter_upwards with y
    by_cases h : y ∈ Y
    · simp only [ψ, indicator_of_mem h, norm_one, le_refl]
    · simp only [ψ, indicator_of_notMem h, norm_zero, zero_le_one]
  let J := (scalarMul ψ m).comp (T.compLpL 2 μ)
  have act (u : H) : ⇑(J u) =ᵐ[μ] fun y => ψ y • T (u y) := by
    filter_upwards [scalarMul_ae ψ m (T.compLp u), T.coeFn_compLp u] with y h t
    exact h.trans (congrArg (fun v => ψ y • v) t)
  refine ⟨J, fun u v => ⟨?_, ?_⟩⟩
  · intro h
    have hu := act u
    rw [h] at hu
    filter_upwards [hu, act v] with y a b hy
    have hY : y ∈ Y := hy
    simpa only [ψ, indicator_of_mem hY, one_smul] using a.symm.trans b
  · intro h
    apply Lp.ext
    filter_upwards [act u, act v, h] with y a b hy
    rw [a, b]
    by_cases hY : y ∈ Y
    · rw [hy hY]
    · simp only [ψ, indicator_of_notMem hY, zero_smul]

private theorem core_tail_agree {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (k : ℕ) (J : V →L[ℂ] V) (R : ℝ)
    (u v : Lp V 2 μ)
    (same : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → J (u x) = J (v x)) :
    ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R →
      J (angularTail k u x) = J (angularTail k v x) := by
  let χ := (Iic R).indicator (fun _ : ℝ => (1:ℝ))
  have meas : Measurable χ := measurable_const.indicator measurableSet_Iic
  have unit (r : ℝ) : |χ r| ≤ 1 := by
    by_cases hr : r ∈ Iic R
    · simp only [χ, indicator_of_mem hr, abs_one, le_refl]
    · simp only [χ, indicator_of_notMem hr, abs_zero, zero_le_one]
  have inn : ∀ᵐ x ∂μ, χ ‖x‖ • J (u x) = χ ‖x‖ • J (v x) := by
    filter_upwards [same] with x hx
    by_cases hr : ‖x‖ ∈ Iic R
    · exact congrArg (fun p : V => χ ‖x‖ • p) (hx (mem_closedBall_zero_iff.mpr hr))
    · simp only [χ, indicator_of_notMem hr, zero_smul]
  have out := physical_localized_tail_agree k J χ meas unit (u := u) (v := v) inn
  filter_upwards [out, J.coeFn_compLp (angularTail k u), J.coeFn_compLp (angularTail k v)]
    with x ho hu hv hx
  have hr : ‖x‖ ∈ Iic R := mem_closedBall_zero_iff.mp hx
  have eq : J.compLp (angularTail k u) x = J.compLp (angularTail k v) x := by
    simpa only [localizedTail, χ, indicator_of_mem hr, Complex.ofReal_one, one_smul] using ho
  exact hu.symm.trans (eq.trans hv)

private theorem core_tail_relation {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (k : ℕ) (R : ℝ)
    (u v : Lp V 2 μ) (P : V → V → Prop)
    (op : ∃ J : V →L[ℂ] V, ∀ p q, J p = J q ↔ P p q)
    (same : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → P (u x) (v x)) :
    ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → P (angularTail k u x) (angularTail k v x) := by
  refine op.elim fun J act => ?_
  have sameJ : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → J (u x) = J (v x) := by
    filter_upwards [same] with x hx hr
    exact (act (u x) (v x)).mpr (hx hr)
  filter_upwards [core_tail_agree k J R u v sameJ] with x hx hr
  exact (act (angularTail k u x) (angularTail k v x)).mp (hx hr)

theorem physical_gated_tail_agree (k : ℕ) (T : K →L[ℂ] K) (R s : ℝ)
    (u v : Lp H 2 μ)
    (same : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → ∀ᵐ y ∂μ,
      y ∈ closedBall (0:Phys) s → T (u x y) = T (v x y)) :
    ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) s →
      T (angularTail k u x y) = T (angularTail k v x y) :=
  core_tail_relation (V := H) k R u v
    (fun p q : H => ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) s → T (p y) = T (q y))
    (core_tail_operator T s) same

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
