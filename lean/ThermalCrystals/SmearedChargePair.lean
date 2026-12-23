module

public import ThermalCrystals.GreenSmearing

/-! # The point-charge correction for the convolution of two charges

The potential `1/|x|` of a point charge minus the potential of a smeared charge `ρ` is `pointShort
ρ`, and its integral is `pointShortMass ρ`. This integral is additive under convolution of charges,
by associativity of the Coulomb convolution. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped Convolution ENNReal ContDiff

namespace ThermalCrystals

/-- The convolution of two charge profiles. Its potential is the interaction of the two charges.
-/
abbrev Interacting.bumpPairProfile (ρ σ : Phys → ℝ) : Phys → ℝ := ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ

/-- Multiplication of real numbers as a continuous bilinear map. -/
abbrev mulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ

/-- The Coulomb potential of a smeared charge is smooth. -/
theorem bare_smear_smooth {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    ContDiff ℝ ∞ (greenBareCoulomb ⋆[mulR, volume] ρ) :=
  hρ.hasCompactSupport.contDiff_convolution_right _ greenBareCoulomb_locallyIntegrable hρ.smooth

/-- The Coulomb convolution with two smeared charges is associative. -/
theorem bare_conv_assoc {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ)
    (x : Phys) :
    ((greenBareCoulomb ⋆[mulR, volume] σ) ⋆[mulR, volume] ρ) x =
      (greenBareCoulomb ⋆[mulR, volume] (σ ⋆[mulR, volume] ρ)) x := by
  have nV : (fun y => ‖greenBareCoulomb y‖) = greenBareCoulomb :=
    funext fun y => Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))
  have nσ : (fun y => ‖σ y‖) = σ := funext fun y => Real.norm_of_nonneg (hσ.nonneg y)
  have nρ : (fun y => ‖ρ y‖) = ρ := funext fun y => Real.norm_of_nonneg (hρ.nonneg y)
  have hc := greenSmear_convolution_data hσ hρ
  refine convolution_assoc mulR mulR mulR mulR (fun x y z => by simp [mul_assoc])
    greenBareCoulomb_locallyIntegrable.aestronglyMeasurable hσ.smooth.continuous.aestronglyMeasurable
    hρ.smooth.continuous.aestronglyMeasurable ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      hσ.hasCompactSupport.convolutionExists_right _ greenBareCoulomb_locallyIntegrable hσ.smooth.continuous y
  · rw [nσ, nρ]
    exact Eventually.of_forall fun y => hρ.hasCompactSupport.convolutionExists_right _
      hσ.integrable.locallyIntegrable hρ.smooth.continuous y
  · rw [nV, nσ, nρ]
    exact hc.hasCompactSupport.convolutionExists_right _ greenBareCoulomb_locallyIntegrable hc.smooth.continuous x

/-- The difference of the point and the smeared potential, for the convolution of two charges. -/
theorem pointShort_pair {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ)
    (x : Phys) :
    pointShort (Interacting.bumpPairProfile ρ σ) x =
      pointShort ρ x + (pointShort σ ⋆[mulR, volume] ρ) x := by
  have i1 := hρ.hasCompactSupport.convolutionExists_right mulR greenBareCoulomb_locallyIntegrable
    hρ.smooth.continuous x
  have i2 := hρ.hasCompactSupport.convolutionExists_right mulR
    ((bare_smear_smooth hσ).continuous.locallyIntegrable (μ := volume)) hρ.smooth.continuous x
  have e1 : (pointShort σ ⋆[mulR, volume] ρ) x =
      (greenBareCoulomb ⋆[mulR, volume] ρ) x -
        ((greenBareCoulomb ⋆[mulR, volume] σ) ⋆[mulR, volume] ρ) x := by
    show (∫ t, mulR (pointShort σ t) (ρ (x - t))) = (∫ t, mulR (greenBareCoulomb t) (ρ (x - t))) -
      ∫ t, mulR ((greenBareCoulomb ⋆[mulR, volume] σ) t) (ρ (x - t))
    rw [← integral_sub i1 i2]
    congr 1
    funext t
    simp only [pointShort, ContinuousLinearMap.mul_apply']
    ring
  have symm : σ ⋆[mulR, volume] ρ = ρ ⋆[mulR, volume] σ :=
    convolution_symm mulR (by ext; simp)
  rw [e1, bare_conv_assoc hρ hσ x, symm]
  simp only [pointShort, Interacting.bumpPairProfile]
  ring

/-- **The constant of the splitting is additive** under convolution of charges. -/
theorem pointShortMass_pair {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ) :
    pointShortMass (Interacting.bumpPairProfile ρ σ) = pointShortMass ρ + pointShortMass σ := by
  have hfun : pointShort (Interacting.bumpPairProfile ρ σ) =
      fun x => pointShort ρ x + (pointShort σ ⋆[mulR, volume] ρ) x := funext (pointShort_pair hρ hσ)
  unfold pointShortMass
  rw [hfun, integral_add (pointShort_integrable hρ)
    ((pointShort_integrable hσ).integrable_convolution _ hρ.integrable),
    integral_convolution _ (pointShort_integrable hσ) hρ.integrable, hρ.mass_one]
  simp

end ThermalCrystals
