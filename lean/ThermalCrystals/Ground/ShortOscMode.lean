import ThermalCrystals.Ground.ShortPairDiff
import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.TheoremJLimit

/-! Receiver oscillation of a single lower angular mode. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Separate the two variations from the finite approximation error. -/
private theorem product_variation {u v x y w : ℂ} {B r δ : ℝ}
    (hb : 0 ≤ B) (hδ : 0 < δ)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (huv : ‖u - v‖ ≤ B*r)
    (hxy : ‖x - y‖ ≤ δ/(B+1)) :
    ‖u*x - v*w‖ ≤ (B*r*‖y‖ + B*‖y-w‖) + δ := by
  rw [show u*x - v*w = ((u-v)*y + v*(y-w)) + u*(x-y) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right huv (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  · rw [norm_mul]
    refine (mul_le_mul hu hxy (norm_nonneg _) hb).trans ?_
    rw [mul_div_assoc',div_le_iff₀ (by positivity : 0 < B+1)]
    linarith

/-- The centre on each sphere uses the varying coefficient at zero.
Its convergence in the volume is unnecessary. -/
theorem receiver_mode {d k : ℕ} {L B : ℝ} {a : Chart d → ℂ}
    (hL : 0 < L) (ha : TheoremJScalarLimit d L a)
    (f : ℕ → Chart k → ℂ) (g : ℕ → Phys → ℂ) (hb : 0 ≤ B)
    (hg : ∀ᶠ n in atTop, ∀ y : Phys, ‖y‖ ≤ L →
      ‖g n y‖ ≤ B ∧ ‖g n y - g n 0‖ ≤ B * ‖y‖)
    (approx : ∀ᵐ z ∂volume.restrict (ball (0 : Chart k) L), ∀ δ > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
        ‖f n (z.1,‖z.2‖ • (ω : Phys)) -
          radialTransfer d k a (z.1,‖z.2‖ • (ω : Phys))‖ ≤ δ) :
    ReceiverDifference L (fun n z => g n z.2 * f n z) := by
  have drift : (fun z : Chart d => B * ‖z.2‖ * ‖a z‖) =o[𝓝 0]
      fun z => radius z ^ (2 : ℝ) := by
    have mixed := theoremJ_mixed_isLittleO_two' (d := d) (a := 3/2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have prod := ha.gain.small.norm_left.isBigO.mul
      (Asymptotics.isBigO_refl (fun z : Chart d => ‖z.2‖ ^ (1 : ℝ)) (𝓝 0))
    refine ((prod.trans_isLittleO mixed).const_mul_left B).congr_left fun z => ?_
    rw [Real.rpow_one]
    ring
  let A := radialTransfer d k a
  have small : (fun z : Chart k => B * ‖z.2‖ * ‖A z‖ + B * ‖A z - A (z.1,0)‖)
      =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
    have osc := (theoremJ_mixed_isLittleO_two ha.gain.holder).norm_left.const_mul_left B
    have transferred := theoremJ_isLittleO_radialMap (k := k) (drift.add osc)
    exact transferred
  let good := fun z : Chart k => ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
      ‖f n (z.1,‖z.2‖ • (ω : Phys)) - A (z.1,‖z.2‖ • (ω : Phys))‖ ≤ δ
  refine ⟨good,approx,?_⟩
  intro ε hε
  obtain ⟨ρ,hρ,cap⟩ := Metric.mem_nhds_iff.mp (small.bound hε)
  filter_upwards [ball_mem_nhds (0 : Chart k) hL,ball_mem_nhds (0 : Chart k) hρ] with z hz hzρ
  intro ok δ hδ
  filter_upwards [hg,ok (δ/(B+1)) (by positivity)] with n hn close
  refine ⟨g n 0 * A (z.1,0),?_⟩
  filter_upwards [close] with ω hω
  let w : Chart k := (z.1,‖z.2‖ • (ω : Phys))
  have hw : ‖w.2‖ ≤ L :=
    (norm_snd_le w).trans (mem_ball_zero_iff.mp (theoremJ_sphere_point_mem_ball hz ω)).le
  have main : B * ‖w.2‖ * ‖A w‖ + B * ‖A w - A (w.1,0)‖ ≤ ε * ‖radius w ^ (2 : ℝ)‖ :=
    (Real.le_norm_self _).trans (cap (theoremJ_sphere_point_mem_ball hzρ ω))
  have hr : radius w = radius z := by
    simp only [w,radius,norm_smul,norm_norm,norm_eq_of_mem_sphere ω,mul_one]
  rw [hr] at main
  exact (product_variation (w := A (z.1,0)) hb hδ (hn w.2 hw).1
    (hn 0 (by simpa using hL.le)).1 (hn w.2 hw).2 hω).trans (add_le_add main le_rfl)

end ThermalCrystals.Ground.JOrigin
