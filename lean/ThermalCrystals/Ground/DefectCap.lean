import ThermalCrystals.Ground.ShortCap

/-! A translated ninth-power bound for the limit of convex tail means. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap
open private hull_representative from ThermalCrystals.Ground.ShortCap

private theorem hull_translated_bound {α : Type*} {f : ℕ → α → ℂ} {n : ℕ}
    {w : α → ℂ} (hw : w ∈ convexHull ℝ (f '' Set.Ici n)) {z : α} {c : ℂ} {r : ℝ}
    (bound : ∀ j ≥ n, ‖f j z - c‖ ≤ r) : ‖w z - c‖ ≤ r := by
  rw [← dist_eq_norm, ← mem_closedBall]
  refine (mem_convexHull_iff.mp hw) {u : α → ℂ | u z ∈ closedBall c r} ?_ ?_
  · rintro _ ⟨j,hj,rfl⟩
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact bound j hj)
  · intro u hu v hv a b ha hb hab
    change u z ∈ closedBall c r at hu
    change v z ∈ closedBall c r at hv
    exact convex_closedBall c r hu hv ha hb hab

/-- The error is measurable and satisfies the bound everywhere, including on
receiver spheres missed by the almost-everywhere convergence of the means. -/
theorem defect_cap {d : ℕ} {L B : ℝ} (hB : 0 ≤ B) (f : ℕ → Chart d → ℂ)
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)))
    {y : ℕ → Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    {v : Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    (tail : ∀ n, y n ∈ convexHull ℝ ((fun j => (hf j).toLp (f j)) '' Set.Ici n))
    (lim : Tendsto y atTop (𝓝 v))
    (g : Chart d → ℂ) (cg : ContinuousOn g (ball 0 L))
    (cap : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ‖f n z - g z‖ ≤ B * ‖z.1‖^9 + δ) :
    ∃ e : Chart d → ℂ, Measurable e ∧ (∀ z, ‖e z‖ ≤ B * ‖z.1‖^9) ∧
      (fun z => g z + e z) =ᵐ[volume.restrict (ball 0 L)] v := by
  classical
  choose w hw eq using fun n => hull_representative f hf (tail n)
  obtain ⟨φ,hφ,pt⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have bound : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖v z - g z‖ ≤ B * ‖z.1‖^9 := by
    filter_upwards [cap,pt,ae_all_iff.mpr eq] with z hc hz he
    have hwz : Tendsto (fun i => w (φ i) z) atTop (𝓝 (v z)) :=
      hz.congr fun i => he (φ i)
    have sub : Tendsto (fun i => w (φ i) z - g z) atTop (𝓝 (v z - g z)) :=
      hwz.sub tendsto_const_nhds
    refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto sub.norm ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hc δ hδ)
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with i hi
    exact hull_translated_bound (z := z) (hw (φ i)) (fun j hj => hN j (hi.trans hj))
  let G := (ball (0 : Chart d) L).piecewise g (fun _ => 0)
  have mG : Measurable G := cg.measurable_piecewise continuousOn_const measurableSet_ball
  let E := fun z => v z - G z
  have mE : Measurable E := (Lp.stronglyMeasurable v).measurable.sub mG
  let A := {z : Chart d | ‖E z‖ ≤ B * ‖z.1‖^9}
  have mA : MeasurableSet A :=
    measurableSet_le mE.norm (measurable_const.mul (measurable_fst.norm.pow_const (9 : ℕ)))
  refine ⟨A.indicator E,mE.indicator mA,?_,?_⟩
  · intro z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      exact hz
    · rw [indicator_of_notMem hz,norm_zero]
      exact mul_nonneg hB (pow_nonneg (norm_nonneg _) _)
  · filter_upwards [ae_restrict_mem measurableSet_ball,bound] with z hz hb
    have hE : E z = v z - g z := by
      unfold E G
      rw [piecewise_eq_of_mem _ _ _ hz]
    have ha : z ∈ A := by
      change ‖E z‖ ≤ B * ‖z.1‖^9
      rwa [hE]
    rw [indicator_of_mem ha,hE,add_comm,sub_add_cancel]

end ThermalCrystals.Ground.JOrigin
