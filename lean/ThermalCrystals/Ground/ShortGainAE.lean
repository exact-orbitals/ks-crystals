import ThermalCrystals.Ground.ShortSphere

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Clipping a null set of directions preserves every angular coefficient. -/
private theorem sphere_bound_ae {d : ℕ} (f : Chart d → ℂ) (z : Chart d)
    {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure, ‖f (z.1, ‖z.2‖ • (ω : Phys))‖ ≤ M) :
    ‖chartPi1 f z‖ ≤ pi1Const * M := by
  let g : Chart d → ℂ := fun x => if ‖f x‖ ≤ M then f x else 0
  have same : chartPi1 f z = chartPi1 g z := by
    unfold chartPi1 partialWave
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold angCoeff
    refine integral_congr_ae ?_
    filter_upwards [bound] with ω hω
    simp only [g,ite_eq_left hω]
  rw [same]
  refine chartPi1_norm_le g z fun ω => ?_
  dsimp only [g]
  split
  · assumption
  · rwa [norm_zero]

/-- Only essential oscillation matters. The chart set is fixed for all tolerances.
The centre may depend on the sphere and volume, avoiding any pointwise axis read. -/
def ReceiverDifference {d : ℕ} (L : ℝ) (q : ℕ → Chart d → ℂ) : Prop :=
  ∃ ok : Chart d → Prop, (∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z) ∧
      ∀ ε > (0:ℝ), ∀ᶠ z : Chart d in 𝓝 0, ok z → ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
        ∃ c : ℂ, ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
          ‖q n (z.1, ‖z.2‖ • (ω : Phys)) - c‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ + δ

/-- Each sphere may have its own centre, chosen after the index and tolerances.
The projection sees neither that constant nor any exceptional directions. -/
theorem displacement_cap_ae {d : ℕ} {L : ℝ} {q : ℕ → Chart d → ℂ}
    (hL : 0 < L) (hi : ∀ n, IntegrableOn (q n) (ball 0 L))
    (bd : ReceiverDifference L q) :
    ∃ ok : Chart d → Prop, (∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z) ∧
      ∀ ε > (0:ℝ), ∀ᶠ z : Chart d in 𝓝 0, ok z → ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
        ‖chartPi1 (q n) z‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ + δ := by
  obtain ⟨ok,full,cap⟩ := bd
  let slices := fun z : Chart d => ∀ n, Integrable
    (fun ω : sphere (0 : Phys) 1 => q n (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure
  refine ⟨fun z => ok z ∧ slices z,full.and (ae_all_iff.mpr (fun n => ae_slice (hi n))),?_⟩
  intro ε hε
  have hp : 0 < pi1Const + 1 := by linarith [pi1Const_nonneg]
  have scale (t : ℝ) (ht : 0 < t) : pi1Const * (t / (pi1Const + 1)) ≤ t := by
    rw [mul_div_assoc',div_le_iff₀ hp]
    linarith
  filter_upwards [ball_mem_nhds (0 : Chart d) hL,
    cap (ε / (pi1Const + 1)) (div_pos hε hp)] with z hz h
  rintro ⟨ho,hs⟩ δ hδ
  filter_upwards [h ho (δ / (pi1Const + 1)) (div_pos hδ hp)] with n hn
  obtain ⟨c,hc⟩ := hn
  let k : Chart d → ℂ := fun _ => c
  have hk := theoremJ_slice_integrable_of_continuousOn (f := k) continuousOn_const hz
  have split := chartPi1_add_at (f := q n - k) (g := k) (z := z) ((hs n).sub hk) hk
  have zero : chartPi1 k z = 0 := partialWave_one_eq_zero_of_even (fun _ => c) (fun _ => rfl) _
  simp only [Pi.sub_apply,sub_add_cancel,zero,add_zero] at split
  rw [split]
  refine (sphere_bound_ae (q n - k) z (add_nonneg
    (mul_nonneg (div_pos hε hp).le (norm_nonneg (radius z ^ (2:ℝ))))
    (div_pos hδ hp).le) hc).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (scale ε hε) (norm_nonneg _)) (scale δ hδ)

end ThermalCrystals.Ground.JOrigin
