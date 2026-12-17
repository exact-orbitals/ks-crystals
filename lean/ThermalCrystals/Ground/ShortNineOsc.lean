import ThermalCrystals.Ground.ShortPairDiff

/-! A ninth-order Taylor remainder has negligible receiver oscillation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap JOrigin
open private JOrigin.ae_receiver_sphere from ThermalCrystals.Ground.ShortPairDiff

namespace JOrigin

/-- One full-measure set of receiver spheres suffices for the whole tail.
The first radius stays fixed on each sphere, so zero serves as centre. -/
theorem nine_osc {d : ℕ} {L B : ℝ} {f : ℕ → Chart d → ℂ}
    (hL : 0 < L) (hb : 0 ≤ B)
    (bound : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖f n z‖ ≤ B * ‖z.1‖ ^ 9) :
    ReceiverDifference L f := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound
  let good := fun z : Chart d => z ∈ ball 0 L → ∀ n ≥ N, ‖f n z‖ ≤ B * ‖z.1‖ ^ 9
  have tail : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ∀ n ≥ N, ‖f n z‖ ≤ B * ‖z.1‖ ^ 9 := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have full : ∀ᵐ z ∂volume, good z := (ae_restrict_iff' measurableSet_ball).mp tail
  let slice := fun z : Chart d => ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
    good (z.1, ‖z.2‖ • (ω : Phys))
  refine ⟨slice,ae_restrict_of_ae (JOrigin.ae_receiver_sphere full),?_⟩
  have small := (theoremJ_radius_rpow_isLittleO (d := d) (p := ((9 : ℕ) : ℝ))
    (q := 2) (by norm_num) (by norm_num)).const_mul_left B
  intro ε hε
  filter_upwards [ball_mem_nhds (0 : Chart d) hL,small.bound hε] with z hz h
  intro hs δ hδ
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨0,?_⟩
  filter_upwards [hs] with ω hw
  rw [sub_zero]
  have cap : B * radius z ^ 9 ≤ ε * ‖radius z ^ (2 : ℝ)‖ := by
    have hh : B * radius z ^ ((9 : ℕ) : ℝ) ≤ ε * ‖radius z ^ (2 : ℝ)‖ :=
      (Real.le_norm_self _).trans h
    rwa [Real.rpow_natCast] at hh
  exact (hw (theoremJ_sphere_point_mem_ball hz ω) n hn).trans
    ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (theoremJ_fst_le_radius z) 9) hb).trans
      (cap.trans (le_add_of_nonneg_right hδ.le)))

end JOrigin
end ThermalCrystals.Ground
