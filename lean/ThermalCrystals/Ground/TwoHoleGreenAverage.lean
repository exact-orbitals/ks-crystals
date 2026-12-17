import ThermalCrystals.Ground.TwoHolePacketGeometry
import ThermalCrystals.PhysicalSmearChoice

/-! # Radial Coulomb averages in the smooth two-hole chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Laplacian Topology Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary

open private pointShort_weak_real from ThermalCrystals.GreenSmearing
open private green_ball_offPole greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

/-- In three physical dimensions the one-sided Ewald shift is `2π/3` times the second
moment of the inserted probability. -/
theorem twoHole_pointShortMass_moment {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) :
    pointShortMass ρ = (2*Real.pi/3) * ∫ x, ρ x * ‖x‖^2 := by
  have h := pointShort_weak_real newtonEnclosedMassLaw euclidean_newton_poisson hρ
    (fun x : Phys => ‖x‖^2) (contDiff_norm_sq ℝ)
  simp only [laplacian_norm_sq_phys, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_sub, integral_mul_const] at h
  unfold pointShortMass
  linarith

private theorem tiny_smear_clearance (S : Lattice) (θ : Cell) (hne : θ ≠ 0) :
    ∃ r > (0:ℝ), ∃ U : Set Cell, IsOpen U ∧ θ ∈ U ∧ ∀ z ∈ U, z ≠ 0 ∧ TorusDistGe S r z := by
  let D := ‖toCoordCLM S‖
  let r := dist θ 0 / (2*(D+1))
  have hD : 0 ≤ D := norm_nonneg _
  have hθ : 0 < dist θ 0 := dist_pos.mpr hne
  have hp : 0 < 2*(D+1) := by positivity
  have hr : 0 < r := div_pos hθ hp
  have eqr : r * (2*(D+1)) = dist θ 0 := div_mul_cancel₀ _ hp.ne'
  let U : Set Cell := {z | D*r < dist z 0}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  refine ⟨r,hr,U,hU, ?_, ?_⟩
  · change D*r < dist θ 0
    nlinarith [mul_nonneg hD hr.le]
  · intro z hz
    change D*r < dist z 0 at hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simpa using (lt_of_le_of_lt (mul_nonneg hD hr.le) hz)
    refine ⟨hz0, ?_⟩
    intro v hv
    have zero : greenProjection S 0 = 0 := by
      change toCell (S.A⁻¹.mulVec 0) = 0
      rw [Matrix.mulVec_zero]; rfl
    have hd := dist_twoHoleProjection_le S v 0
    simp only [zero,hv,dist_zero_right] at hd
    rw [dist_zero_right] at hz
    by_contra! h
    exact (not_lt_of_ge (hd.trans (mul_le_mul_of_nonneg_left h.le hD))) hz

/-- The smooth local representative used by the two-tag chart obeys the one-sided radial
smearing identity at every nonzero point, simultaneously for all smears. -/
theorem twoHole_pointSplitRep {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) : GreenPointSplitRep S G g.value := by
  let : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  obtain ⟨H,hH⟩ := greenPointSplitRep_exists hG
  have common (θ : Cell) (hne : θ ≠ 0) : g.value θ = H θ := by
    obtain ⟨r,hr,U,hU,hθ,hclear⟩ := tiny_smear_clearance S θ hne
    obtain ⟨ρ,hρ⟩ := small_green_smear hr
    let F (z : Cell) := smearPotential S G ρ.profile z - pointShortMass ρ.profile/S.vol
    have hc : Continuous F := (greenPhysicalConvolution_continuous S hG.1
      (greenPeriodize_continuous S hρ.smooth hρ.hasCompactSupport')).sub continuous_const
    have he (z : Cell) (hz : z ∈ U) : H z = F z := by
      obtain ⟨hn,hd⟩ := hclear z hz
      rw [hH.2 _ _ hρ z hn, greenPeriodize_pointShort_eq_zero hρ hd, add_zero]
    have ae : g.value =ᵐ[μcell.restrict U] F := by
      filter_upwards [ae_restrict_of_ae (g.ae_eq.trans hH.1), ae_restrict_mem hU.measurableSet] with z h hz
      exact h.trans (he z hz)
    have eqon := μcell.eqOn_open_of_ae_eq ae hU
      (g.continuous.mono fun z hz => (hclear z hz).1) hc.continuousOn
    exact (eqon hθ).trans (he θ hθ).symm
  exact ⟨g.ae_eq.symm, fun r ρ hρ θ hn => (common θ hn).trans (hH.2 r ρ hρ θ hn)⟩

/-- Exact second-moment shift outside the inserted orbital's physical radius. -/
theorem twoHole_smearPotential_exterior {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) {θ : Cell}
    (hd : TorusDistGe S r θ) :
    smearPotential S G ρ θ = g.value θ + (2*Real.pi/(3*S.vol)) * ∫ x, ρ x * ‖x‖^2 := by
  have h := (twoHole_pointSplitRep hG g).2 r ρ hρ θ (hd.ne_zero hρ.radius_pos)
  rw [greenPeriodize_pointShort_eq_zero hρ hd, add_zero, twoHole_pointShortMass_moment hρ] at h
  rw [h]
  ring

private theorem pointShort_in_chart {S : Lattice} {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (hr : r < greenInjectivityRadius S) {x : Phys} (hx : x ∈ ball 0 (greenInjectivityRadius S)) :
    greenPeriodize S (pointShort ρ) (greenProjection S x) = pointShort ρ x := by
  rw [greenPeriodize_eq_periodizedSmear]
  change periodizedSmear S (pointShort ρ) (toCell (toCoord S x)) = _
  rw [periodizedSmear_toCell, tsum_eq_single (0 : Fin 3 → ℤ)]
  · change pointShort ρ (fromCoord S (toCoord S x + fun i => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ))) = _
    have hz : (fun i => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ)) = 0 := by funext i; simp
    rw [hz, add_zero, fromCoord_toCoord]
  · intro m hm
    let v := fromCoord S (toCoord S x + fun i => (m i : ℝ))
    have eqv : v = x + greenLatticeVector S m := by
      change fromCoord S (toCoord S x + _) = x + fromCoord S _
      conv_rhs => lhs; rw [← fromCoord_toCoord S x]
      simp only [fromCoord, ← WithLp.toLp_add, Matrix.mulVec_add]
    by_contra! hn
    have hv : ‖v‖ ≤ r := mem_closedBall_zero_iff.mp (pointShort_support newtonEnclosedMassLaw hρ hn)
    have he : greenLatticeVector S m = v - x := by rw [eqv]; abel
    have hnorm := (greenInjectivityRadius_spec S).2.2 m hm
    rw [he] at hnorm
    have inner := mem_ball_zero_iff.mp hx
    linarith [norm_sub_le v x]

/-- Exact averaged own interaction throughout the displacement chart, including its centre.
The residual Euclidean potential is the nonnegative convolution of the bare Coulomb kernel
with the actual radial probability. -/
theorem twoHole_smearPotential_own {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (hr : r < greenInjectivityRadius S) {x : Phys} (hx : x ∈ ball 0 (greenInjectivityRadius S)) :
    smearPotential S G ρ (greenProjection S x) = twoHoleOwnRegular g x +
      (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x + pointShortMass ρ / S.vol := by
  let U := ball (0:Phys) (greenInjectivityRadius S)
  let F (z : Phys) := smearPotential S G ρ (greenProjection S z)
  let H (z : Phys) := twoHoleOwnRegular g z +
    (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) z + pointShortMass ρ / S.vol
  have hF : Continuous F := (greenPhysicalConvolution_continuous S hG.1
    (greenPeriodize_continuous S hρ.smooth hρ.hasCompactSupport')).comp (greenProjection_openQuotient S).continuous
  have hH : ContinuousOn H U := ((twoHoleOwnRegular_smooth g).continuousOn.add
    (bare_smear_smooth hρ).continuous.continuousOn).add continuousOn_const
  have eq : F =ᵐ[volume.restrict U] H := by
    have hne : ∀ᵐ z ∂(volume : Measure Phys), z ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton (0:Phys))
    filter_upwards [ae_restrict_mem (s := U) measurableSet_ball,
      ae_restrict_of_ae hne] with z hz hn
    have h := (twoHole_pointSplitRep hG g).2 r ρ hρ (greenProjection S z) (green_ball_offPole S hz hn)
    have exp := twoHoleOwnRegular_expansion g hz hn
    change g.value (greenProjection S z) = _ at exp
    rw [pointShort_in_chart hρ hr hz, pointShort, greenBareCoulomb, exp] at h
    dsimp only [F,H]
    linarith
  exact volume.eqOn_open_of_ae_eq eq isOpen_ball hF.continuousOn hH hx

/-- Subtracting the regular own nuclear field leaves a nonpositive attraction in the
trial comparison, also when the first centre is interstitial with charge zero. -/
theorem twoHole_own_attraction_le {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (hr : r < greenInjectivityRadius S) {x : Phys} (hx : x ∈ ball 0 (greenInjectivityRadius S))
    {Z : ℝ} (hZ : 0 ≤ Z) :
    -Z * smearPotential S G ρ (greenProjection S x) ≤
      -Z * (twoHoleOwnRegular g x + pointShortMass ρ/S.vol) := by
  rw [twoHole_smearPotential_own hG g hρ hr hx]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hZ)
  have h : 0 ≤ (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x := by
    change 0 ≤ ∫ z : Phys, ‖z‖⁻¹ * ρ (x-z)
    exact integral_nonneg (fun z => mul_nonneg (inv_nonneg.mpr (norm_nonneg z)) (hρ.nonneg _))
  linarith

end ThermalCrystals.Ground
