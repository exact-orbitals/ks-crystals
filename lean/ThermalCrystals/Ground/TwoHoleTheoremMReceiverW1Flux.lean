import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift

/-! # The ordinary and dual columns of the twice differentiated y drift -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
local instance fluxGraphInner {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (n : ℕ) (I : A →L[ℝ] B) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)


variable {n p : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem cut_test (I : Q →L[ℝ] H) (inj : Function.Injective I) (η : Cutoff 3)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (θ : Q) :
    cutEnergy I η (yGraphTest I φ hs hc θ) =
      yGraphTest I (⇑η * φ) (η.contDiff.mul hs) hc.mul_left θ := by
  apply energyValue_injective I inj
  rw [cutEnergy_value]
  apply Lp.ext
  filter_upwards [cutColumn_ae η (energyValue I (yGraphTest I φ hs hc θ)),
    yGraphTest_value I φ hs hc θ, yGraphTest_value I (⇑η * φ) (η.contDiff.mul hs) hc.mul_left θ]
    with y e h g
  rw [e, h, g, Pi.mul_apply, smul_smul]

private theorem cut_rows (η : Cutoff 3) {d : Column n (Column 3 H)}
    {c : List (Fin n) → ℝ} (h : TopZeroHasRows p d c) :
    TopZeroHasRows p ((tagCutMap η).compLpL 2 volume d) (fun b => ‖(η : Phys →ᵇ ℝ)‖ * c b) :=
  m1_cut_rows η h

end ThermalCrystals.Ground.LiftRegularity
