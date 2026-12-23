module

public import ThermalCrystals.CubicTail
public import ThermalCrystals.PrimitiveMotifNuclearBounds
public import ThermalCrystals.SpectatorChart

/-!
# The level sets of the potential count the nuclear charges

Near a nucleus of charge `Z` the potential is `-Z/|x|` up to a remainder in `L³`, so its level
set `{|v| > t}` there is almost the ball of radius `Z/t`. Over the primitive cell,
`t³ |{|v| > t}|` tends to `(4π/3) ∑ Z³`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

@[expose] public noncomputable section
namespace ThermalCrystals.Interacting
open Spectator

attribute [local instance] NeutralMotif.fintypeSite

/-- The projection of `ℝ³` onto the cell is open. -/
private theorem isOpenMap_projection (Λ : Lattice) : IsOpenMap (greenProjection Λ) := by
  have there : Continuous (toCoord Λ) := by
    unfold toCoord
    exact continuous_const.matrix_mulVec (continuous_pi fun j => by fun_prop)
  have back : Continuous (fromCoord Λ) := by
    unfold fromCoord
    exact (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec continuous_id)
  let e : Phys ≃ₜ (Fin 3 → ℝ) :=
    ⟨⟨toCoord Λ, fromCoord Λ, fromCoord_toCoord Λ, toCoord_fromCoord Λ⟩, there, back⟩
  have h : IsOpenQuotientMap toCell := IsOpenQuotientMap.piMap fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap fun x : ℝ => (x : UnitAddCircle))
  exact h.isOpenMap.comp e.isOpenMap

/-- Off any neighbourhood of its pole the periodic Green function is bounded. -/
private theorem green_bounded_off_pole {Λ : Lattice} {G : Cell → ℝ}
    (g : GreenLocalRepresentative Λ G) {U : Set Cell} (hU : IsOpen U) (h0 : (0 : Cell) ∈ U) :
    ∃ B : ℝ, ∀ θ ∉ U, |g.value θ| ≤ B :=
  hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (g.continuous.mono fun _ hθ hz => hθ (hz ▸ h0))

/-- In the chart around the pole, the level sets of the Coulomb potential are punctured balls. -/
private theorem coulomb_chart_tail (Λ : Lattice) {r : ℝ} (hr : 0 < r)
    (fit : r < greenInjectivityRadius Λ) :
    HasCubicTail (cellMeasure Λ) (fun θ => ‖chartSection Λ r θ‖⁻¹) (4 * Real.pi / 3) := by
  have meas := (chartSection_spec Λ hr.le fit).1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop r⁻¹] with t ht
  have ht0 : 0 < t := (inv_pos.2 hr).trans ht
  have small : t⁻¹ < r := inv_lt_of_inv_lt₀ hr ht
  let E : Set Phys := ball 0 t⁻¹ \ {0}
  have hE : MeasurableSet E := measurableSet_ball.diff (measurableSet_singleton 0)
  have sub : E ⊆ closedBall 0 r := sdiff_subset.trans (ball_subset_closedBall.trans
    (closedBall_subset_closedBall small.le))
  have set_eq : {θ | t < |‖chartSection Λ r θ‖⁻¹|} = chartSection Λ r ⁻¹' E := by
    ext θ
    change t < |‖chartSection Λ r θ‖⁻¹| ↔ chartSection Λ r θ ∈ ball 0 t⁻¹ ∧ chartSection Λ r θ ≠ 0
    rw [abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), mem_ball_zero_iff]
    by_cases h : chartSection Λ r θ = 0
    · simp [h, ht0.le]
    · simp only [ne_eq, h, not_false_eq_true, and_true]
      exact lt_inv_comm₀ ht0 (norm_pos_iff.2 h)
  have volume_eq : cellMeasure Λ (chartSection Λ r ⁻¹' E) = volume (ball (0 : Phys) t⁻¹) := by
    have h := congrArg (fun m : Measure Phys => m E) (chart_restrict_volume Λ hr.le fit)
    simp only [Measure.restrict_apply hE, inter_eq_left.2 sub, Measure.map_apply meas hE] at h
    rw [h]
    exact measure_sdiff_null (measure_singleton 0)
  rw [set_eq, measureReal_def, volume_eq, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_pos.2 ht0).le,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The level sets of the periodic Green function are those of `1/|x|` at high levels. -/
private theorem green_tail {Λ : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative Λ G) :
    HasCubicTail (cellMeasure Λ) g.value (4 * Real.pi / 3) := by
  have hrad := (greenInjectivityRadius_spec Λ).1
  let r := greenInjectivityRadius Λ / 2
  have hr : 0 < r := half_pos hrad
  have fit : r < greenInjectivityRadius Λ := half_lt_self hrad
  obtain ⟨-, right, left, -⟩ := chartSection_spec Λ hr.le fit
  obtain ⟨C, -, -, near⟩ := g.base_bounds hr fit
  obtain ⟨B, hB⟩ := green_bounded_off_pole g (isOpenMap_projection Λ _ (isOpen_ball (x := 0) (ε := r)))
    ⟨0, mem_ball_self hr, greenProjection_zero Λ⟩
  have rest : HasCubicTail (cellMeasure Λ) (fun θ => g.value θ - ‖chartSection Λ r θ‖⁻¹) 0 := by
    have null : ∀ᵐ θ : Cell ∂μcell, θ ≠ 0 := by
      have : μcell {(0 : Cell)} = 0 := by
        unfold μcell
        rw [Measure.pi_singleton]
        exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (measure_singleton _)
      simpa [ae_iff] using this
    refine .of_bounded (C := max C (B + r⁻¹)) ?_
    filter_upwards [Measure.ae_smul_measure null (ENNReal.ofReal Λ.vol)] with θ hθ
    have hz : 0 < ‖chartSection Λ r θ‖ := norm_pos_iff.2 fun h =>
      hθ (by rw [← right θ, h, greenProjection_zero])
    by_cases h : ‖chartSection Λ r θ‖ ≤ r
    · refine le_max_of_le_left ?_
      have := near _ hz h
      rwa [show Λ.lift g.value (chartSection Λ r θ) = g.value θ from congrArg g.value (right θ)] at this
    · refine le_max_of_le_right ((abs_sub _ _).trans (add_le_add (hB θ ?_) ?_))
      · rintro ⟨y, hy, rfl⟩
        have hy' := ball_subset_closedBall hy
        rw [left y hy'] at h
        exact h (mem_closedBall_zero_iff.1 hy')
      · rw [abs_of_pos (inv_pos.2 hz)]
        exact inv_anti₀ hr (not_le.1 h).le
  simpa only [add_sub_cancel] using (coulomb_chart_tail Λ hr fit).add_zero_tail rest

/-- Different nuclei of the motif project to different points of the cell. -/
private theorem site_projection_injective {Λ : Lattice} (M : NeutralMotif Λ) :
    Function.Injective fun a => toCell (toCoord Λ (M.site a)) := by
  intro a b h
  by_contra hne
  have integer (i : Fin 3) : ∃ m : ℤ, (m : ℝ) = toCoord Λ (M.site b) i - toCoord Λ (M.site a) i := by
    have h' : ((toCoord Λ (M.site b) i - toCoord Λ (M.site a) i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact (congrFun h i).symm
    simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
  choose m hm using integer
  refine M.site_distinct hne ⟨m, ?_⟩
  have key := congrArg WithLp.ofLp (fromCoord_toCoord Λ (M.site b))
  have key' := congrArg WithLp.ofLp (fromCoord_toCoord Λ (M.site a))
  rw [funext hm, ← Pi.sub_def, Matrix.mulVec_sub]
  change Λ.A.mulVec _ = _ at key key'
  rw [key, key', add_sub_cancel]

/-- At high levels the nuclear potential of the crystal has the level sets of its separate
Coulomb poles. -/
theorem nuclear_level_sets {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) :
    HasCubicTail (cellMeasure Λ) (nuclear Λ M G) (4 * Real.pi / 3 * ∑ a, M.charge a ^ 3) := by
  classical
  obtain ⟨g⟩ := green_local_regular hG
  let p (a : M.Site) : Cell := toCell (toCoord Λ (M.site a))
  obtain ⟨V, hV, disj⟩ := (finite_range p).t2_separation
  have pole (a : M.Site) : ∃ B : ℝ, ∀ θ ∉ V (p a), |M.charge a * g.value (θ - p a)| ≤ B := by
    obtain ⟨B, hB⟩ := green_bounded_off_pole g
      ((hV (p a)).2.preimage (f := fun θ => θ + p a) (by fun_prop))
      (by simpa only [mem_preimage, zero_add] using (hV (p a)).1)
    refine ⟨M.charge a * B, fun θ hθ => ?_⟩
    rw [abs_mul, abs_of_pos (M.charge_pos a)]
    exact mul_le_mul_of_nonneg_left (hB _ (by simpa only [mem_preimage, sub_add_cancel] using hθ)) (M.charge_pos a).le
  choose B hB using pole
  have vm : AEStronglyMeasurable g.value (cellMeasure Λ) :=
    (hG.1.aestronglyMeasurable.congr g.ae_eq.symm).smul_measure _
  have shift (a : M.Site) : MeasurePreserving (fun θ => θ - p a) (cellMeasure Λ) (cellMeasure Λ) :=
    (measurePreserving_sub_right μcell (p a)).smul_measure _
  have total := HasCubicTail.sum_of_disjoint (μ := cellMeasure Λ) Finset.univ
    (f := fun a θ => M.charge a * g.value (θ - p a)) (U := fun a => V (p a)) (C := ∑ a, |B a|)
    (fun a => ((green_tail g).comp_measurePreserving vm (shift a)).const_mul (M.charge_pos a))
    (fun a => (vm.comp_measurePreserving (shift a)).const_mul _)
    (fun a b hab => disj (mem_range_self a) (mem_range_self b)
      ((site_projection_injective M).ne hab))
    (fun a θ hθ => (hB a θ hθ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |B a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))))
  rw [← Finset.sum_mul, mul_comm] at total
  refine total.congr_ae ?_
  have same (a : M.Site) : ∀ᵐ θ ∂cellMeasure Λ, g.value (θ - p a) = G (θ - p a) :=
    (shift a).quasiMeasurePreserving.ae (Measure.ae_smul_measure g.ae_eq _)
  filter_upwards [ae_all_iff.2 same] with θ hθ
  simp only [nuclear, hθ, p]

/-- **The level sets of the potential count the charges.** If `v + V ∈ L³`, where `V` is the
nuclear potential, then `t³ |{|v| > t}|` over the primitive cell tends to `(4π/3) ∑ Z³` as the
level `t` tends to infinity. -/
theorem potential_level_sets {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) {v : Cell → ℝ}
    (hv : MemLp (fun x => v x + nuclear Λ M G x) 3 μcell) :
    Tendsto (fun t : ℝ => t ^ 3 * (cellMeasure Λ).real {x | t < |v x|}) atTop
      (𝓝 (4 * Real.pi / 3 * ∑ a, M.charge a ^ 3)) := by
  have neg : HasCubicTail (cellMeasure Λ) (fun x => -nuclear Λ M G x)
      (4 * Real.pi / 3 * ∑ a, M.charge a ^ 3) := by
    simpa only [HasCubicTail, abs_neg] using nuclear_level_sets M hG
  simpa only [HasCubicTail, neg_add_cancel_comm_assoc] using
    neg.add_zero_tail (.of_memLp (hv.smul_measure ENNReal.ofReal_ne_top))

end ThermalCrystals.Interacting
