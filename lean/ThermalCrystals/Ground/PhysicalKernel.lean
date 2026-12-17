import ThermalCrystals.Ground.TheoremJTestedEqLift
import ThermalCrystals.Ground.TheoremJBSourceColumn

/-! Physical form of a lifted product-ball average at the origin.
The radial Jacobian cancels the singular power of the partial wave.
The physical kernel uses a solid harmonic, so it is continuous at x = 0. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground
open AxisBootstrap Transport

namespace AxisBootstrap
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Remove the compact support condition on the radial test by cutting the
input column off on the actual integration ball. -/
theorem setIntegral_degreeLift_ball {h : ℝ} {K : Chart d → ℝ} (hK : Continuous K)
    (rad : ∀ (X X' : Dim (2*d+1)) (y : Dim 1), ‖X‖ = ‖X'‖ → K (X,y) = K (X',y))
    (i : Fin (2*d+1)) {V : Phys × Phys → H} (hV : IntegrableOn V (ball (0 : Chart 0) h)) :
    ∫ z in ball (0 : Chart d) h, K z • degreeLift d i V z =
      liftConst d • ∫ p in ball (0 : Chart 0) h, liftTest d i K p • V p := by
  let W := (ball (0 : Chart 0) h).indicator V
  let T := fun z : Chart d => min 1 (max 0 (h+1-‖z‖)) * K z
  have hT : Continuous T :=
    (continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))).mul hK
  have ht (z : Chart d) (hz : z ∉ ball (0 : Chart d) (h+1)) : T z = 0 := by
    have hn : h+1 ≤ ‖z‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hz)
    simp only [T, max_eq_left (sub_nonpos.mpr hn), min_eq_right zero_le_one, zero_mul]
  have hcomp : HasCompactSupport T :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Chart d) (h+1))
      (fun z hz => ht z (fun hi => hz (ball_subset_closedBall hi)))
  have hrad (X X' : Dim (2*d+1)) (y : Dim 1) (he : ‖X‖ = ‖X'‖) :
      T (X,y) = T (X',y) := by
    simp only [T, Prod.norm_def, he, rad X X' y he]
  have heq (z : Chart d) (hz : z ∈ ball (0 : Chart d) h) : T z = K z := by
    have hb : 1 ≤ h+1-‖z‖ := by linarith [mem_ball_zero_iff.mp hz]
    unfold T
    rw [min_eq_left (hb.trans (le_max_right _ _)), one_mul]
  have hi : Integrable W := hV.integrable_indicator measurableSet_ball
  have lift := setIntegral_smul_degreeLift hT hcomp ht hrad i
    (V := W) hi.integrableOn
  have left : (fun z => T z • degreeLift d i W z) =
      (ball (0 : Chart d) h).indicator (fun z => K z • degreeLift d i V z) := by
    funext z
    by_cases hz : z ∈ ball (0 : Chart d) h
    · unfold W
      rw [indicator_of_mem hz, heq z hz, degreeLift_indicator i hz]
    · have hout (ω : sphere (0 : Phys) 1) :
          ((‖z.1‖ • (ω : Phys), z.2) : Phys × Phys) ∉ ball (0 : Chart 0) h := by
        simpa only [mem_ball_zero_iff, Prod.norm_def, norm_smul, norm_norm,
          norm_eq_of_mem_sphere ω, mul_one] using hz
      rw [indicator_of_notMem hz]
      simp only [degreeLift, angCoeff, W, indicator_of_notMem (hout _), smul_zero,
        integral_zero]
  have right : (fun p => liftTest d i T p • W p) =
      (ball (0 : Chart 0) h).indicator (fun p => liftTest d i K p • V p) := by
    funext p
    by_cases hp : p ∈ ball (0 : Chart 0) h
    · have hjoin : tagJoin d p ∈ ball (0 : Chart d) h := by
        rwa [mem_ball_zero_iff, norm_tagJoin, ← mem_ball_zero_iff]
      simp only [liftTest, W, indicator_of_mem hp, heq _ hjoin]
    · simp only [W, indicator_of_notMem hp, smul_zero]
  rw [left, right, setIntegral_indicator measurableSet_ball, setIntegral_indicator measurableSet_ball,
    inter_eq_self_of_subset_right (ball_subset_ball (by linarith : h ≤ h+1)),
    inter_eq_self_of_subset_right (ball_subset_ball (by linarith : h ≤ h+1))] at lift
  exact lift

/-- Both gauge factors transfer unchanged, and the physical harmonic
already contains the full power of the first radius. -/
theorem liftTest_gauge (Z ζ : ℝ) (d : ℕ) (i : Fin (2*d+1)) (p : Chart 0) :
    liftTest d i (fun z => Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖)) p =
      Real.exp (twoHoleKappa Z d * ‖p.1‖ + ζ * ‖p.2‖) * sphHarm d i p.1 := by
  simp only [liftTest, tagJoin_apply, norm_tagEmbed]

end AxisBootstrap

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

end GroundCell
end ThermalCrystals.Ground
