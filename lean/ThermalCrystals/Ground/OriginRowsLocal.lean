import ThermalCrystals.Ground.TheoremJInstanceConvergent
import ThermalCrystals.Ground.TheoremJProducer
import ThermalCrystals.Ground.TheoremJRowSplitAssemblyAux

/-! Simultaneous scalar extraction, with only tail estimates at each point. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- A continuous representative of one row. The extra δ is sent to zero
after passing to the limit. In particular a finite cell need not have
zero value on its axis. -/
structure Row (d : ℕ) (L : ℝ) where
  u : ℕ → Chart d → ℂ
  equi : EquicontinuousOn u (closedBall 0 L)
  B : ℝ
  nonneg : 0 ≤ B
  bound : ∀ n, ∀ z ∈ closedBall (0 : Chart d) L, ‖u n z‖ ≤ B
  radial : ∀ n, TagRadialOn (u n) (ball 0 L)
  axis : ∀ y : Dim 1, ‖y‖ < L → Tendsto (fun n => u n (0,y)) atTop (𝓝 0)
  centred : ∀ ε > (0 : ℝ), ∀ᶠ z : Chart d in 𝓝 0, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
    ‖u n z‖ ≤ ε * ‖‖z.1‖ ^ (3/2 : ℝ)‖ + δ ∧
    ‖u n z - u n (z.1,0)‖ ≤ ε * ‖‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ)‖ + δ

variable {d : ℕ} {L Z ζ : ℝ} {θ : ℕ → ℕ} {a : Chart d → ℂ}

structure Row.Limit (r : Row d L) (θ : ℕ → ℕ) (a : Chart d → ℂ) : Prop where
  point : ∀ z ∈ closedBall (0 : Chart d) L, Tendsto (fun n => r.u (θ n) z) atTop (𝓝 (a z))
  cont : ContinuousOn a (closedBall 0 L)

theorem Row.Limit.scalar {r : Row d L} (ha : r.Limit θ a) (hL : 0 < L)
    (mono : StrictMono θ) : TheoremJScalarLimit d L a := by
  have onBall (z : Chart d) (hz : z ∈ ball 0 L) := ha.point z (ball_subset_closedBall hz)
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · intro x x' y hx eq
    have hx' : (x',y) ∈ ball (0 : Chart d) L := by
      simpa only [mem_ball_zero_iff, Prod.norm_def, eq] using hx
    exact tendsto_nhds_unique ((onBall _ hx).congr'
      (Eventually.of_forall fun n => r.radial (θ n) x x' y hx eq)) (onBall _ hx')
  · intro y hy
    have hy' : ((0,y) : Chart d) ∈ ball 0 L := by
      simpa only [mem_ball_zero_iff,Prod.norm_def,norm_zero,max_lt_iff] using And.intro hL hy
    exact tendsto_nhds_unique (onBall _ hy') ((r.axis y hy).comp mono.tendsto_atTop)
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [ball_mem_nhds (0 : Chart d) hL,r.centred ε hε] with z hz he
    refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto (onBall z hz).norm ?_
    exact (mono.tendsto_atTop.eventually (he δ hδ)).mono fun n hn => hn.1
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [ball_mem_nhds (0 : Chart d) hL,r.centred ε hε] with z hz he
    have hz' : ((z.1,0) : Chart d) ∈ ball 0 L := by
      simp only [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,norm_zero] at hz ⊢
      exact ⟨hz.1,hL⟩
    refine le_of_forall_pos_le_add fun δ hδ =>
      le_of_tendsto ((onBall z hz).sub (onBall _ hz')).norm ?_
    exact (mono.tendsto_atTop.eventually (he δ hδ)).mono fun n hn => hn.2

/-- Only the finitely many rows actually present are extracted. All earlier
limits are preserved by the common further refinement. -/
theorem common {ι : Type} [Finite ι] {e : ι → ℕ} (r : ∀ t, Row (e t) L)
    (mono : StrictMono θ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ a : ∀ t, Chart (e t) → ℂ,
      ∀ t, (r t).Limit (fun n => θ (χ n)) (a t) := by
  let P := fun (t : ι) (ν : ℕ → ℕ) => ∃ a, (r t).Limit ν a
  have pick (t : ι) (ν : ℕ → ℕ) (_ : StrictMono ν) :
      ∃ χ, StrictMono χ ∧ P t (fun n => ν (χ n)) := by
    let f := fun n => (r t).u (ν n)
    have he : EquicontinuousOn f (closedBall (0 : Chart (e t)) L) :=
      (equicontinuous_restrict_iff f).mp
        (((equicontinuous_restrict_iff (r t).u).mpr (r t).equi).comp ν)
    obtain ⟨χ,hχ,a,_,_,point,cont,_,_⟩ := theoremJ_extraction f (fun _ _ _ => 0)
      (fun _ _ => 0) he (fun n => (r t).bound (ν n))
      (fun _ _ _ => by simpa using (r t).nonneg) (fun _ _ => by simpa using (r t).nonneg)
    exact ⟨χ,hχ,a,point,cont⟩
  have keep (t : ι) (ν χ : ℕ → ℕ) (hχ : StrictMono χ) (h : P t ν) :
      P t (fun n => ν (χ n)) := by
    obtain ⟨a,point,cont⟩ := h
    exact ⟨a,fun z hz => (point z hz).comp hχ.tendsto_atTop,cont⟩
  obtain ⟨χ,hχ,all⟩ := exists_subseq_forall P pick keep θ mono
  exact ⟨χ,hχ,fun t => (all t).choose,fun t => (all t).choose_spec⟩

end ThermalCrystals.Ground.JOrigin
