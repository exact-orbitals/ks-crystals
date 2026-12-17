import ThermalCrystals.Ground.LiftInteriorSquaredMask

/-! # The first localized derivative from the supported physical energy equation -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The first physical mixed derivative needs one derivative of the localized
weighted form-dual source. The full ambient forcing only needs to be L². The
original equation is tested exactly in its admissible transverse directions. -/
theorem first_gain_from_supported_equation (I : F →L[ℝ] H) (D : F → Prop) (w : energyGraph n I)
    (G : Column n H) (S : Column n F) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ → (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
      EnergyEquationAt I w θ G S)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y) (compat : I.comp A=K.comp I)
    (sym : K.toLinearMap.IsSymmetric) (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v))+‖E (I v)‖^2)
    (range : ∀ f, D (A (A f))) (χ : Cutoff n) (inside : tsupport (⇑χ)⊆U)
    (dS : Fin n → Column n F)
    (weak : HasHilbertWeakGradientN (cutColumn χ (weightedFlux A (ContinuousLinearMap.id ℝ F) S)) (fun j => dS j))
    (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z=cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) ∧
      ‖z‖ ≤ Real.sqrt 2*(‖cutColumn χ (K.compLpL 2 volume G)‖ + ‖chartError I χ (transverseMask I A K compat w)‖) +
        ‖dS i‖ + (‖cutColumn (cutDeriv i χ) (E.compLpL 2 volume (energyValue I w))‖+
          ‖cutColumn χ (E.compLpL 2 volume (energyGradient I i w))‖) +
        ‖cutEnergy I (cutDeriv i χ) (transverseMask I A K compat w)‖ := by
  let P := ContinuousLinearMap.id ℝ F
  have readId (f : Column n F) : P.compLpL 2 volume f=f := Lp.ext (P.coeFn_compLpL f)
  apply localized_successor_on_squared_mask I P A K E compat sym ims χ w G S dS weak _ i
  intro v θ
  have test := squared_mask_equation_of_admissible I A K compat D range w G S U base
    (cutEnergy I χ v) (cutEnergy_interior I U χ inside v)
  simpa only [EnergyEquationAt,transverseMask_cutEnergy,readId,θ] using test

end ThermalCrystals.Ground.LiftRegularity
