import ThermalCrystals.Ground.AxisBootstrapAxialInjectivity

/-! # Removing the fixed harmonic coefficients from a small axial trace -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ray_power (y : Dim 1) (β : ℝ) :
    (fun t : ℝ => ‖t•y‖^β) =O[𝓝[>] 0] fun t : ℝ => t^β := by
  apply Asymptotics.IsBigO.of_bound (‖y‖^β)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  simp only [norm_smul,Real.norm_of_nonneg ht.le,Real.mul_rpow ht.le (norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le β),Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
  rw [mul_comm]

private theorem power_little {α β : ℝ} (h : β<α) :
    (fun t : ℝ => t^α) =o[𝓝[>] 0] fun t => t^β := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hp : 0<α-β := sub_pos.mpr h
  have lim : Tendsto (fun t : ℝ => t^(α-β)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,lim.eventually_lt_const hε] with t ht hsmall
  change 0<t at ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    show t^α=t^(α-β)*t^β by rw [← Real.rpow_add ht,sub_add_cancel]]
  exact mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg ht.le _)

private theorem ray_expansion {u : Chart d → E} {β α : ℝ} {m : ℕ} {P : FormalMultilinearSeries ℝ (Chart d) E}
    (hβα : β≤α) (expansion : (fun z => u z-polynomial P m z) =o[𝓝 0] fun z => radius z^β)
    (htrace : (fun y : Dim 1 => u (0,y)) =O[𝓝 0] fun y => ‖y‖^α) (y : Dim 1) :
    (fun t : ℝ => ∑ k∈Finset.range (m+1), t^k • homogeneousTerm P k (0,y)) =O[𝓝[>] 0] fun t : ℝ => t^β := by
  let w : Chart d := (0,y)
  have trend {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (v : X) :
      Tendsto (fun t : ℝ => t•v) (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => t•v) (𝓝[>] 0) (𝓝 ((0:ℝ)•v)) :=
      ((continuous_id.smul continuous_const : Continuous (fun t : ℝ => t•v)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using H
  have comp : (fun t : ℝ => t^α) =O[𝓝[>] 0] fun t => t^β := by
    rcases lt_or_eq_of_le hβα with h | rfl
    · exact (power_little h).isBigO
    · exact Asymptotics.isBigO_refl _ _
  have U := ((htrace.comp_tendsto (trend y)).trans (ray_power y α)).trans comp
  have rr (t : ℝ) : radius (t•w)=‖t•y‖ := by simp [radius,w,Prod.smul_mk,Real.sqrt_sq (norm_nonneg _)]
  have err := (expansion.isBigO.comp_tendsto (trend w)).trans ((ray_power y β).congr_left (fun t => by simp only [rr,comp_apply]))
  have total := U.sub err
  apply total.congr_left
  intro t
  change u (0,t•y)-(u (t•w)-polynomial P m (t•w))=_
  have hw : u (t•w)=u (0,t•y) := by simp [w,Prod.smul_mk]
  rw [hw,sub_sub_cancel]
  change (∑ k∈Finset.range (m+1), homogeneousTerm P k (t•w))=_
  simp only [homogeneousTerm_smul,w]

/-- An axial bound through the expansion order kills every lower harmonic term.
At an integer endpoint the top term may instead be removed by the actual parity symmetry. -/
theorem axis_removes_expansion {u : Chart d → E} {β α : ℝ} {m : ℕ} {P : FormalMultilinearSeries ℝ (Chart d) E}
    (hβα : β≤α) (hmβ : (m:ℝ)≤β) (top : (m:ℝ)<β ∨ P m=0)
    (expansion : (fun z => u z-polynomial P m z) =o[𝓝 0] fun z => radius z^β)
    (hrad : ∀ k≤m, TagRadialOn (homogeneousTerm P k) univ)
    (hharm : ∀ k≤m, ∀ z, cartesianLaplacian (homogeneousTerm P k) z=0)
    (htrace : (fun y : Dim 1 => u (0,y)) =O[𝓝 0] fun y => ‖y‖^α) :
    (∀ k≤m, ∀ z, homogeneousTerm P k z=0) ∧ u =o[𝓝 0] fun z => radius z^β := by
  have hz (k : ℕ) (hk : k≤m) (z : Chart d) : homogeneousTerm P k z=0 := by
    apply homogeneousTerm_eq_zero_of_axis P k (hrad k hk) (hharm k hk) _ z
    intro y
    let c (i : ℕ) := homogeneousTerm P i (0,y)
    let poly (t : ℝ) := ∑ i∈Finset.range (m+1), t^i • c i
    have HB : poly =O[𝓝[>] 0] fun t : ℝ => t^β := ray_expansion hβα expansion htrace y
    have bound : poly =O[𝓝[>] 0] fun t : ℝ => t^m := by
      rcases lt_or_eq_of_le hmβ with h | h
      · simpa only [Real.rpow_natCast] using HB.trans (power_little h).isBigO
      · simpa only [← h,Real.rpow_natCast] using HB
    have highest : (fun t : ℝ => t^m • c m) =O[𝓝[>] 0] fun t => t^m := by
      apply Asymptotics.IsBigO.of_bound ‖c m‖
      exact .of_forall fun _ => by rw [norm_smul,mul_comm]
    have lower := bound.sub highest
    simp only [poly,Finset.sum_range_succ,add_sub_cancel_right] at lower
    have hlow := axial_coefficients_eq_zero_of_bigO m c lower
    rcases lt_or_eq_of_le hk with hk | heq
    · exact hlow k hk
    · subst k
      rcases top with ht | hzero
      · have small : poly =o[𝓝[>] 0] fun t : ℝ => t^m := by
          simpa only [Real.rpow_natCast] using HB.trans_isLittleO (power_little ht)
        have vanish (t : ℝ) : (∑ i∈Finset.range m, t^i • c i)=0 :=
          Finset.sum_eq_zero fun i hi => by rw [hlow i (Finset.mem_range.mp hi),smul_zero]
        exact axial_coefficient_eq_zero_of_littleO m (c m) (small.congr_left (fun t => by simp [poly,Finset.sum_range_succ,vanish]))
      · simp [homogeneousTerm,hzero]
  refine ⟨hz,expansion.congr_left ?_⟩
  intro z
  change u z-(∑ i∈Finset.range (m+1), homogeneousTerm P i z)=u z
  rw [Finset.sum_eq_zero (fun i hi => hz i (by simpa using hi) z),sub_zero]

end ThermalCrystals.Ground.AxisBootstrap
