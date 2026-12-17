import ThermalCrystals.Ground.AuxGain
import ThermalCrystals.Ground.TheoremJLimit

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap
open private flipY flipY_preserves from ThermalCrystals.Ground.AuxGain

/-- A centred limit of the finite Taylor polynomial suffices. Its ninth-order
error need not converge or admit a common limit on receiver spheres. -/
theorem aux_gain_of_nine {d : ℕ} {L D : ℝ} {f : ℕ → Chart d → ℂ} {g : Chart d → ℂ}
    (hg : CentredGain g)
    (err : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ‖f n z - g z‖ ≤ D * ‖z.1‖ ^ 9 + δ) : AuxGain L f := by
  let ok := fun z : Chart d => ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
    ‖f n z - g z‖ ≤ D * ‖z.1‖ ^ 9 + δ
  have full : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z ∧ ok (flipY z) := by
    have h := (ae_restrict_iff' measurableSet_ball).mp err
    refine (ae_restrict_iff' measurableSet_ball).mpr ?_
    filter_upwards [h,(flipY_preserves (d := d)).quasiMeasurePreserving.ae h] with z hz hr hz'
    exact ⟨hz hz',hr (by simpa only [flipY,mem_ball_zero_iff,Prod.norm_def,norm_neg] using hz')⟩
  have nine {p : ℝ} (hp : 0 ≤ p) (lt : p < 9) :
      (fun z : Chart d => D * ‖z.1‖ ^ 9) =o[𝓝 0] fun z => radius z ^ p := by
    have h := (theoremJ_fst_rpow_isBigO_radius (d := d) (p := ((9 : ℕ) : ℝ))
      (by norm_num)).trans_isLittleO (theoremJ_radius_rpow_isLittleO hp (by simpa using lt))
    simpa only [Real.rpow_natCast] using h.const_mul_left D
  have small := hg.small.trans_isBigO (theoremJ_fst_rpow_isBigO_radius (by norm_num))
  have odd := theoremJ_mixed_isLittleO_two hg.holder
  have ht : Tendsto (flipY (d := d)) (𝓝 0) (𝓝 0) := by
    have c : Continuous (flipY (d := d)) := continuous_fst.prodMk continuous_snd.neg
    simpa only [show flipY (0 : Chart d) = 0 from by ext <;> simp [flipY]] using c.tendsto 0
  have triangle (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  refine ⟨2,by norm_num,fun z => ok z ∧ ok (flipY z),full,fun ε hε => ?_⟩
  have quarter : 0 < ε / 4 := by positivity
  have a := (nine (p := 3/2) (by norm_num) (by norm_num)).bound one_pos
  have b := (nine (p := 2) (by norm_num) (by norm_num)).bound quarter
  filter_upwards [small.bound one_pos,a,b,odd.bound quarter,ht.eventually (odd.bound quarter)]
    with z hz ha hb ho hr
  intro good δ hδ
  filter_upwards [good.1 _ (half_pos hδ),good.2 _ (half_pos hδ)] with n hn hm
  have ha' := (Real.le_norm_self _).trans ha
  have hb' := (Real.le_norm_self _).trans hb
  constructor
  · exact (norm_le_norm_sub_add (f n z) (g z)).trans (by linarith only [hn,ha',hz,hδ])
  · have left := triangle (f n z) (g z) (g (z.1,0))
    have right := triangle (f n (flipY z)) (g (flipY z)) (g (z.1,0))
    have eq : radius (flipY z) = radius z := by simp [flipY,radius]
    rw [eq] at hr
    refine (triangle (f n z) (g (z.1,0)) (f n (flipY z))).trans ?_
    rw [norm_sub_rev (g (z.1,0))]
    simp only [flipY] at hm hr right ⊢
    linarith only [hn,hm,left,right,ho,hr,hb']

end ThermalCrystals.Ground.JOrigin
