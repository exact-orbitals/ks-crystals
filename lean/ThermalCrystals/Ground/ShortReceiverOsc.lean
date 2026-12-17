import ThermalCrystals.Ground.ShortPairDiff

/-! The pure receiver integral is negligible on almost every receiver sphere. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap JOrigin
open private JOrigin.ae_receiver_sphere from ThermalCrystals.Ground.ShortPairDiff

namespace JOrigin

/-- Intersect the tails at countably many tolerances before passing to
receiver spheres. The linear receiver factor leaves a half power to spare. -/
theorem receiver_small {d : ℕ} {L B : ℝ} {f : ℕ → Chart d → ℂ}
    (hL : 0 < L) (hb : 0 ≤ B)
    (bound : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖f n z‖ ≤ B * ‖z.2‖ * (‖z.1‖ ^ (3/2:ℝ) + δ)) :
    ReceiverDifference L f := by
  let η := fun k : ℕ => 1 / (k + 1 : ℝ)
  choose N hN using fun k : ℕ => eventually_atTop.mp (bound (η k) (by unfold η; positivity))
  let good := fun z : Chart d => z ∈ ball 0 L → ∀ k, ∀ n ≥ N k,
    ‖f n z‖ ≤ B * ‖z.2‖ * (‖z.1‖ ^ (3/2:ℝ) + η k)
  have tail (k : ℕ) : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ∀ n ≥ N k,
      ‖f n z‖ ≤ B * ‖z.2‖ * (‖z.1‖ ^ (3/2:ℝ) + η k) := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N k ≤ n
    · exact (hN k n hn).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have full : ∀ᵐ z ∂volume, good z :=
    (ae_restrict_iff' measurableSet_ball).mp (ae_all_iff.mpr tail)
  let slice := fun z : Chart d => ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
    good (z.1,‖z.2‖ • (ω : Phys))
  refine ⟨slice,ae_restrict_of_ae (JOrigin.ae_receiver_sphere full),?_⟩
  have small := (theoremJ_radius_rpow_isLittleO (d := d) (p := 3/2+1)
    (q := 2) (by norm_num) (by norm_num)).const_mul_left B
  intro ε hε
  filter_upwards [ball_mem_nhds (0 : Chart d) hL,small.bound hε] with z hz h
  intro hs δ hδ
  have hp : 0 < B * ‖z.2‖ + 1 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (div_pos hδ hp)
  filter_upwards [eventually_ge_atTop (N k)] with n hn
  refine ⟨0,?_⟩
  filter_upwards [hs] with ω hw
  have cap := hw (theoremJ_sphere_point_mem_ball hz ω) k n hn
  simp only [norm_smul,norm_norm,norm_eq_of_mem_sphere ω,mul_one] at cap
  rw [sub_zero]
  refine cap.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have mixed := theoremJ_mixed_le_radius z (a := 3/2) (b := 1) (by norm_num) (by norm_num)
    rw [Real.rpow_one,mul_comm] at mixed
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left mixed hb).trans ((Real.le_norm_self _).trans h)
  · refine (mul_le_mul_of_nonneg_left hk.le (mul_nonneg hb (norm_nonneg _))).trans ?_
    rw [mul_div_assoc',div_le_iff₀ hp]
    linarith

end JOrigin
end ThermalCrystals.Ground
