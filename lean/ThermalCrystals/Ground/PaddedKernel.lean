import ThermalCrystals.Ground.PhysicalKernel

/-! Smear the lifted variable on a smaller ball than the receiver. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground
open AxisBootstrap Transport

def paddedKernel (Z ζ u h : ℝ) (d : ℕ) (i : Fin (2*d+1)) : Phys × Phys → ℝ :=
  (ball (0 : Phys) u ×ˢ ball (0 : Phys) h).indicator fun p =>
    ((volume.real (ball (0 : PartialWaveSpace d) u ×ˢ ball (0 : Phys) h))⁻¹ * liftConst d) *
      (Real.exp (twoHoleKappa Z d * ‖p.1‖ + ζ * ‖p.2‖) * sphHarm d i p.1)

theorem paddedKernel_memLp (Z ζ u h : ℝ) (d : ℕ) (i : Fin (2*d+1)) :
    MemLp (paddedKernel Z ζ u h d i) 2 (volume.restrict (ball (0 : Phys × Phys) h)) := by
  let k := fun p : Phys × Phys =>
    ((volume.real (ball (0 : PartialWaveSpace d) u ×ˢ ball (0 : Phys) h))⁻¹ * liftConst d) *
      (Real.exp (twoHoleKappa Z d * ‖p.1‖ + ζ * ‖p.2‖) * sphHarm d i p.1)
  have hc : Continuous k :=
    continuous_const.mul ((Real.continuous_exp.comp
      ((continuous_const.mul continuous_fst.norm).add
        (continuous_const.mul continuous_snd.norm))).mul
          ((continuous_sphHarm d i).comp continuous_fst))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Phys × Phys) h).exists_bound_of_continuousOn
    hc.continuousOn
  have : IsFiniteMeasure ((volume : Measure (Phys × Phys)).restrict (ball 0 h)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hm : MemLp k 2 (volume.restrict (ball (0 : Phys × Phys) h)) :=
    MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_ball).mono fun p hp => hC p (ball_subset_closedBall hp))
  exact hm.indicator (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet

namespace AxisBootstrap

theorem paddedLift_average {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u h : ℝ} (huh : u ≤ h) {V : Phys × Phys → H}
    (hi : IntegrableOn V (ball (0 : Chart 0) h)) (Z ζ : ℝ) (d : ℕ) (i : Fin (2*d+1)) :
    (⨍ z in ball (0 : PartialWaveSpace d) u ×ˢ ball (0 : Phys) h,
      Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) • degreeLift d i V z) =
    ∫ p in ball (0 : Chart 0) h, paddedKernel Z ζ u h d i p • V p := by
  let K := fun z : Chart d => Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖)
  let U := ball (0 : PartialWaveSpace d) u ×ˢ ball (0 : Phys) h
  let P := ball (0 : Phys) u ×ˢ ball (0 : Phys) h
  let W := P.indicator V
  have hU : MeasurableSet U := measurableSet_ball.prod measurableSet_ball
  have hP : MeasurableSet P := measurableSet_ball.prod measurableSet_ball
  have us : U ⊆ ball (0 : Chart d) h :=
    (Set.prod_mono (ball_subset_ball huh) (Subset.refl _)).trans (ball_prod_same _ _ _).subset
  have hk : Continuous K := Real.continuous_exp.comp
    ((continuous_const.mul continuous_fst.norm).add (continuous_const.mul continuous_snd.norm))
  have rad (X X' : Dim (2*d+1)) (y : Dim 1) (he : ‖X‖ = ‖X'‖) :
      K (X,y) = K (X',y) := by simp only [K, he]
  have hw : IntegrableOn W (ball (0 : Chart 0) h) := Integrable.indicator hi hP
  have eq : (∫ z in U, K z • degreeLift d i V z) =
      ∫ z in ball (0 : Chart d) h, K z • degreeLift d i W z := by
    have ind : (∫ z in ball (0 : Chart d) h, U.indicator
        (fun z => K z • degreeLift d i V z) z) =
        ∫ z in U, K z • degreeLift d i V z := by
      rw [setIntegral_indicator hU, inter_eq_self_of_subset_right us]
    rw [← ind]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have mem (ω : sphere (0 : Phys) 1) :
        ((‖z.1‖ • (ω : Phys),z.2) : Phys × Phys) ∈ P ↔ z ∈ U := by
      simp only [P, U, mem_prod, mem_ball_zero_iff, norm_smul, norm_norm,
        norm_eq_of_mem_sphere ω, mul_one]
    by_cases hzu : z ∈ U
    · rw [indicator_of_mem hzu]
      have hlift : degreeLift d i W z = degreeLift d i V z := by
        simp only [degreeLift, angCoeff, W, indicator_of_mem ((mem _).mpr hzu)]
      rw [hlift]
    · rw [indicator_of_notMem hzu]
      simp only [degreeLift, angCoeff, W, indicator_of_notMem (mt (mem _).mp hzu),
        smul_zero, integral_zero]
  change (⨍ z in U, K z • degreeLift d i V z) = _
  rw [setAverage_eq, eq, setIntegral_degreeLift_ball hk rad i hw, smul_smul, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ P
  · unfold P at hp
    simp only [K, liftTest_gauge, W, paddedKernel, P, U, indicator_of_mem hp, smul_smul]
  · unfold P at hp
    simp only [W, paddedKernel, P, indicator_of_notMem hp, smul_zero, zero_smul]

end AxisBootstrap

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

def paddedSmear (hN : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ δ u h : ℝ)
    (d : ℕ) (i : Fin (2*d+1)) : ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2) :=
  ∫ p in ball (0 : Phys × Phys) h, paddedKernel Z ζ u h d i p •
    E.twoHolePhysicalSmoothMask c R δ (E.twoHoleChartColumn hN c R p)

set_option maxHeartbeats 600000 in
theorem paddedSmear_eq_average (hN : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ δ : ℝ)
    {u h : ℝ} (huh : u ≤ h) (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * h < 1 / 2)
    (d : ℕ) (i : Fin (2*d+1)) :
    E.paddedSmear hN c R Z ζ δ u h d i =
    ⨍ z in ball (0 : PartialWaveSpace d) u ×ˢ ball (0 : Phys) h,
      E.twoHolePhysicalSmoothMask c R δ (E.twoHoleLiftedMode hN c R Z ζ d i z) := by
  let A := E.twoHolePhysicalSmoothMask c R δ
  let F := E.twoHoleChartColumn hN c R
  let K := fun z : Chart d => Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖)
  let U := ball (0 : PartialWaveSpace d) u ×ˢ ball (0 : Phys) h
  have us : U ⊆ ball (0 : Chart d) h :=
    (Set.prod_mono (ball_subset_ball huh) (Subset.refl _)).trans (ball_prod_same _ _ _).subset
  have hcol : MemLp F 2 (volume.restrict (ball (0 : Phys × Phys) h)) := by
    apply (memLp_two_iff_lintegral
      (E.twoHoleChartColumn_stronglyMeasurable hN c R).aestronglyMeasurable.restrict).mpr
    rw [← ball_prod_same]
    exact E.lintegral_twoHoleChartColumn_lt_top hN c R hfit
  have : IsFiniteMeasure ((volume : Measure (Phys × Phys)).restrict (ball 0 h)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn F (ball (0 : Phys × Phys) h) := hcol.integrable one_le_two
  have eq : (∫ z in U, A (E.twoHoleLiftedMode hN c R Z ζ d i z)) =
      ∫ z in U, K z • degreeLift d i (fun p => A (F p)) z := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset us
      (ae_angCoeff_clm (d := d) A ⟨d,i⟩ hi)] with z hz
    change A (K z • (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d,i⟩ (fun x => F (x,z.2)) ‖z.1‖) = _
    rw [A.map_smul_of_tower, A.map_smul_of_tower, hz]
    rfl
  have lifted : (⨍ z in U, K z • degreeLift d i (fun p => A (F p)) z) =
      E.paddedSmear hN c R Z ζ δ u h d i :=
    paddedLift_average huh (V := fun p => A (F p)) (A.integrable_comp hi) Z ζ d i
  rw [setAverage_eq] at lifted ⊢
  rw [eq]
  exact lifted.symm

end GroundCell
end ThermalCrystals.Ground
