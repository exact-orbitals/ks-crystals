import ThermalCrystals.Ground.OriginRowsLocal

/-! A finite family only needs a centred gain on subsequential limits. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

variable {d : ℕ} {L : ℝ}

/-- The gauge is applied before this comparison. The little-o rate belongs
to the limit of the extracted sequence. -/
def GainOn (L : ℝ) (u : ℕ → Chart d → ℂ) : Prop :=
  ∃ a : Chart d → ℂ, CentredGain a ∧
    ∀ z ∈ ball (0 : Chart d) L, Tendsto (fun n => u n z) atTop (𝓝 (a z))

theorem GainOn.row {u : ℕ → Chart d → ℂ} {B : ℝ}
    (gain : GainOn L u) (hL : 0 < L)
    (he : EquicontinuousOn u (closedBall 0 L))
    (hb : ∀ n, ∀ z ∈ closedBall (0 : Chart d) L, ‖u n z‖ ≤ B)
    (radial : ∀ n, TagRadialOn (u n) (ball 0 L))
    (axis : ∀ y : Phys, ‖y‖ < L → Tendsto (fun n => u n (0,y)) atTop (𝓝 0)) :
    ∃ r : Row d L, r.u = u := by
  obtain ⟨a,ha,point⟩ := gain
  have hn : 0 ≤ B := (norm_nonneg _).trans (hb 0 0 (mem_closedBall_self hL.le))
  refine ⟨⟨u,he,B,hn,hb,radial,axis,?_⟩,rfl⟩
  intro ε hε
  filter_upwards [ball_mem_nhds (0 : Chart d) hL,
    Asymptotics.isLittleO_iff.mp ha.small hε,
    Asymptotics.isLittleO_iff.mp ha.holder hε] with z hz small holder
  intro δ hδ
  have hz' : ((z.1,0) : Chart d) ∈ ball 0 L := by
    simp only [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,norm_zero] at hz ⊢
    exact ⟨hz.1,hL⟩
  have v := (point z hz).norm
  have w := ((point z hz).sub (point _ hz')).norm
  exact ((v.eventually (gt_mem_nhds (lt_add_of_le_of_pos small hδ))).and
    (w.eventually (gt_mem_nhds (lt_add_of_le_of_pos holder hδ)))).mono
      fun _ h => ⟨h.1.le,h.2.le⟩

end ThermalCrystals.Ground.JOrigin
