import Mathlib.MeasureTheory.Function.L2Space
import ThermalCrystals.Ground.AxisBootstrapChartMass

/-! A strongly convergent choice of convex averages of tails preserves
each scalar test that already has a prescribed limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

theorem test_limit {d : ℕ} {L : ℝ} (f : ℕ → Chart d → ℂ)
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)))
    {y : ℕ → Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    {v : Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    (tail : ∀ n, y n ∈ convexHull ℝ ((fun j => (hf j).toLp (f j)) '' Set.Ici n))
    (lim : Tendsto y atTop (𝓝 v)) (φ : Chart d → ℝ) (hc : Continuous φ)
    (hs : HasCompactSupport φ) {b : ℂ}
    (conv : Tendsto (fun n => ∫ z in ball (0 : Chart d) L, φ z • f n z) atTop (𝓝 b)) :
    b = ∫ z in ball (0 : Chart d) L, φ z • v z := by
  let μ := volume.restrict (ball (0 : Chart d) L)
  have test : MemLp φ 2 volume := hc.memLp_of_hasCompactSupport hs
  have m : MemLp (fun z => (φ z : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (test.restrict (ball 0 L))
  let T := (innerSL ℂ (m.toLp _)).restrictScalars ℝ
  have pair (u : Lp ℂ 2 μ) (g : Chart d → ℂ) (hg : ⇑u =ᵐ[μ] g) :
      T u = ∫ z in ball (0 : Chart d) L, φ z • g z := by
    change inner ℂ (m.toLp _) u = ∫ z, φ z • g z ∂μ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp,hg] with z ht hu
    rw [ht,hu,RCLike.inner_apply',Complex.conj_ofReal,Complex.real_smul]
  let w := fun j => (hf j).toLp (f j)
  have original : Tendsto (fun j => T (w j)) atTop (𝓝 b) :=
    conv.congr' (Eventually.of_forall fun j => (pair (w j) (f j) (hf j).coeFn_toLp).symm)
  have averaged : Tendsto (fun n => T (y n)) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (original.eventually (ball_mem_nhds b hε))
    filter_upwards [eventually_ge_atTop N] with n hn
    have sub : w '' Set.Ici n ⊆ T.toLinearMap ⁻¹' ball b ε := by
      rintro _ ⟨j,hj,rfl⟩
      exact hN j (hn.trans hj)
    exact convexHull_min sub ((convex_ball b ε).linear_preimage T.toLinearMap) (tail n)
  exact (tendsto_nhds_unique averaged ((T.continuous.tendsto v).comp lim)).trans
    (pair v v (EventuallyEq.refl _ _))

end ThermalCrystals.Ground.JOrigin
