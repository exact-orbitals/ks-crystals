import ThermalCrystals.Ground.ShortLowRead
import ThermalCrystals.Ground.ShortPairDiff
import ThermalCrystals.Ground.ShortPairSmall

/-! Uniform approximation on almost every receiver sphere for a retained lower mode. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private JOrigin.ae_receiver_sphere from ThermalCrystals.Ground.ShortPairDiff
open private JOrigin.row_uniform from ThermalCrystals.Ground.ShortPairSmall

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p

/-- The index at which the error is small can be chosen before the direction. -/
theorem low_sphere {φ θ : ℕ → ℕ} {d : ℕ} {L : ℝ} {a : Chart d → ℂ}
    {v : Row d L} (lim : v.Limit θ a) (i : Fin (2*d+1)) (ξ : ∀ n, T.TestColumn (φ n))
    (rep : ∀ n, v.u (θ n) =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R d i (ξ n)) (hL : 0 < L) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
        ‖inner ℂ (ξ n) ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff
          (T.two (φ n)) c R d i ‖z.1‖ (‖z.2‖ • (ω : Phys))) -
          radialTransfer d T.q a (z.1,‖z.2‖ • (ω : Phys))‖ ≤ δ := by
  have eq := T.read_low_eq (v := v) (θ := θ) i ξ rep
  have good := (ae_restrict_iff' measurableSet_ball).mp (ae_all_iff.mpr eq)
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [JOrigin.ae_receiver_sphere good] with z hz mem
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (JOrigin.row_uniform lim) δ hδ] with n hn
  filter_upwards [hz] with ω he
  have hw := theoremJ_sphere_point_mem_ball mem ω
  let w := theoremJ_radialMap d T.q (z.1,‖z.2‖ • (ω : Phys))
  have inside : w ∈ closedBall (0 : Chart d) L := by
    unfold w
    rw [mem_closedBall_zero_iff,theoremJ_radialMap_norm]
    exact (mem_ball_zero_iff.mp hw).le
  rw [← he hw n,← dist_eq_norm_sub,dist_comm]
  exact (hn w inside).le

end CFinalGDRetained
end ThermalCrystals.Ground
