import ThermalCrystals.Ground.PhysicalSecondTagSourceHardy
import ThermalCrystals.Ground.LiftRadialDriftColumnGradient
import ThermalCrystals.Ground.LiftModeDrift

/-! # One derivative on the receiver test and one on the radial kinetic product -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
open private scalar_mem from ThermalCrystals.Ground.PhysicalSecondTagSourceHardy

variable {H Q : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private theorem step_ae (I : Q →L[ℝ] H) (ζ : ℝ) (t k : Fin 3) (u : energyGraph 3 I) :
    ⇑(m1DriftStep I ζ t k u) =ᵐ[volume] fun y =>
      hardyCartesianDerivative (liftDriftComponent ζ t) [k] y • energyValue I u y +
        liftDriftComponent ζ t y • energyGradient I k u y := by
  let v : Column 3 H := secondTagHardyMap I u
  let d : Column 3 H := energyGradient (n := 3) I k u
  let f : Column 3 H := secondTagDriftMap ζ t [k] v
  let g : Column 3 H := secondTagDriftMap ζ t [] d
  change ⇑(f + g) =ᵐ[volume] _
  filter_upwards [volume.ae_ne (0 : Phys), Lp.coeFn_add f g,
    secondTagDriftMap_ae ζ t [k] v, secondTagHardyMap_ae I u,
    secondTagDriftMap_ae ζ t [] d] with y hy he h1 hv h0
  have left : f y = hardyCartesianDerivative (liftDriftComponent ζ t) [k] y • energyValue I u y := by
    change f y = _ at h1
    change v y = _ at hv
    rw [h1, hv, smul_smul, mul_assoc, List.length_singleton, pow_one,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), mul_one]
  have right : g y = liftDriftComponent ζ t y • energyGradient I k u y := by
    change g y = _ at h0
    simpa only [List.length_nil, pow_zero, mul_one, hardyCartesianDerivative, d] using h0
  exact he.trans (congrArg₂ (fun a b : H => a + b) left right)

private theorem drift_weak (I : Q →L[ℝ] H) (ζ : ℝ) (t : Fin 3) (u : energyGraph 3 I) :
    HasHilbertWeakGradientN (fun y => liftDriftComponent ζ t y • energyValue I u y)
      (fun k => m1DriftStep I ζ t k u) := by
  obtain ⟨base, hg, step⟩ := radial_drift_column_gradient (by decide : 2 < 3) ζ t
    (energyValue I u) (fun k => energyGradient I k u) (energyValue_gradient I u)
  exact weakGradient_congr_ae step (jetColumn_ae base)
    (fun k => (jetColumn_ae (hg k)).trans (step_ae I ζ t k u).symm)

private theorem derivative_pair (I : Q →L[ℝ] H) (j : Fin 3) (d : Column 3 H)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (θ : Q) :
    inner ℝ d (energyGradient I j (yGraphTest I φ hs hc θ)) =
      inner ℝ (yProbe (yTestDerivative j φ) d) (I θ) := by
  have eq : energyGradient I j (yGraphTest I φ hs hc θ) =
      jetColumn (fun y => yTestDerivative j φ y • I θ) :=
    gradient_rowsOf (jetColumn (fun y => φ y • θ))
      (fun i => jetColumn (fun y => yTestDerivative i φ y • I θ)) j
  have c := (yTestDerivative_smooth j hs).continuous
  have s : HasCompactSupport (yTestDerivative j φ) := hc.fderiv_apply ℝ (yAxis j)
  have hi := ((Lp.memLp d).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport c s
  rw [eq, L2.inner_def]
  change _ = (innerSLFlip ℝ (I θ)) (∫ y, yTestDerivative j φ y • d y)
  rw [← (innerSLFlip ℝ (I θ)).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae (scalar_mem c s (I θ))] with y h
  rw [h]
  change inner ℝ (d y) (yTestDerivative j φ y • I θ) = inner ℝ (yTestDerivative j φ y • d y) (I θ)
  rw [real_inner_smul_right, real_inner_smul_left]

/-- The minus sign in the principal receiver forcing cancels the one
integration by parts. The identity includes the receiver pole. -/
theorem m1_drift_test (I : Q →L[ℝ] H) (ζ : ℝ) (t j k : Fin 3)
    (u : energyGraph 3 (ContinuousLinearMap.id ℝ H))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (θ : Q) :
    -inner ℝ (yProbe (yTestDerivative k (yTestDerivative j φ)) (fun y =>
      liftDriftComponent ζ t y • energyValue (ContinuousLinearMap.id ℝ H) u y)) (I θ) =
      inner ℝ (m1DriftStep (ContinuousLinearMap.id ℝ H) ζ t k u)
        (energyGradient I j (yGraphTest I φ hs hc θ)) := by
  rw [yProbe_first (drift_weak _ ζ t u) _ (yTestDerivative_smooth j hs)
    (hc.fderiv_apply ℝ (yAxis j)) k, inner_neg_left, neg_neg, derivative_pair]

end ThermalCrystals.Ground.LiftRegularity
