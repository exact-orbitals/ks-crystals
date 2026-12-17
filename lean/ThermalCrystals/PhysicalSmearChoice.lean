import ThermalCrystals.GibbsShortRangeGreenTransfer

/-! # Choosing an admissible physical smear for any fixed lattice -/
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary

/-- At any prescribed positive radius there is a smooth radial unit smear
with open-ball support, in both interfaces used by the thermal proof. -/
theorem small_green_smear {a : ℝ} (ha : 0 < a) :
    ∃ η : NeutralSmear, GreenSmear a η.profile := by
  let f (x : Phys) := expNegInvGlue (a^2-‖x‖^2)
  have smooth : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have support : Function.support f ⊆ ball 0 a := by
    intro x hx
    have h : ¬ a^2-‖x‖^2 ≤ 0 := fun he => hx (expNegInvGlue.zero_iff_nonpos.mpr he)
    rw [Metric.mem_ball,dist_zero_right]
    nlinarith [norm_nonneg x]
  have compact : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 a) (support.trans ball_subset_closedBall)
  let m := ∫ x, f x
  have hm : 0 < m := smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact (fun _ => expNegInvGlue.nonneg _) (x:=0) (by simp [f,expNegInvGlue.zero_iff_nonpos,ha.ne'])
  let η : NeutralSmear := {
    profile := fun x => m⁻¹*f x
    smooth := contDiff_const.mul smooth
    compact := compact.mul_left
    radial := fun x y h => by simp [f,h]
    nonneg := fun _ => mul_nonneg (inv_nonneg.mpr hm.le) (expNegInvGlue.nonneg _)
    mass := by rw [integral_const_mul,show (∫ x, f x)=m from rfl,inv_mul_cancel₀ hm.ne'] }
  refine ⟨η,ha,η.smooth,η.radial,η.nonneg,?_,η.smooth.continuous.integrable_of_hasCompactSupport η.compact,η.mass⟩
  intro x hx
  apply support
  exact fun h => hx (by simp [η,h])

/-- The separation radius and physical smear can be chosen before the
supercell size for any fixed lattice and any prescribed positive scale. -/
theorem physical_smear_geometry (Λ : Lattice) {d : ℝ} (hd : 0 < d) :
    ∃ (δ a : ℝ) (η : NeutralSmear), GreenSmear a η.profile ∧ 0 < δ ∧
      (∀ n : Fin 3 → ℤ, n ≠ 0 → 8*δ < ‖fromCoord Λ (fun i => (n i:ℝ))‖) ∧
      2*a ≤ δ ∧ 4*a < d := by
  have hc : Continuous (toCoord Λ) := (Matrix.toLin' Λ.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have near : {x : Phys | ‖toCoord Λ x‖ < 1} ∈ 𝓝 0 := (isOpen_lt hc.norm continuous_const).mem_nhds
    (by change ‖toCoord Λ 0‖ < 1; rw [show toCoord Λ 0=0 from Matrix.mulVec_zero _,norm_zero]; norm_num)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp near
  let δ := r/16
  let a := min (δ/4) (d/8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨η,hη⟩ := small_green_smear ha
  refine ⟨δ,a,η,hη,hδ,?_,by linarith [min_le_left (δ/4) (d/8)],by linarith [min_le_right (δ/4) (d/8)]⟩
  intro n hn
  by_contra! small
  let v := fromCoord Λ (fun i => (n i:ℝ))
  have inside : v ∈ Metric.ball 0 r := by rw [Metric.mem_ball,dist_zero_right]; dsimp [δ] at small; linarith
  have norm : ‖toCoord Λ v‖ < 1 := ball inside
  have coords := toCoord_fromCoord Λ (fun i => (n i:ℝ))
  apply hn
  funext i
  have hi := ((norm_le_pi_norm (toCoord Λ v) i).trans_lt norm)
  rw [show toCoord Λ v i=(n i:ℝ) from congrFun coords i,Real.norm_eq_abs] at hi
  have h' : |n i| < 1 := by exact_mod_cast hi
  obtain ⟨lo,hi⟩ := abs_lt.mp h'
  change n i=0
  omega

end ThermalCrystals.PhysicalBoundary
