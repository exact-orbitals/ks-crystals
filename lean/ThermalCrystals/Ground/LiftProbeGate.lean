import ThermalCrystals.Ground.PhysicalSecondTagSourceHardy
import ThermalCrystals.Ground.LiftTransverseMask

/-! # Testing the lifted gate once and twice on the same graph -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.LiftRegularity

variable {Q E H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A fibre map acts on the vector of a scalar test. -/
theorem probeGateTest (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (act : I.comp C = P.comp I)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    transverseMask I C P act (yGraphTest I ψ hs hc θ) =
      yGraphTest I ψ hs hc (C θ) := by
  apply energyValue_injective I inj
  rw [transverseMask_value]
  apply Lp.ext
  filter_upwards [P.coeFn_compLpL (energyValue I (yGraphTest I ψ hs hc θ)),
    yGraphTest_value I ψ hs hc θ, yGraphTest_value I ψ hs hc (C θ)] with y h a b
  rw [h, a, b, map_smul, show I (C θ) = P (I θ) from DFunLike.congr_fun act θ]

/-- Transport the count action before taking either of the two tests. -/
theorem pairProbeGate (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (R : E ≃L[ℝ] energyGraph 3 I) (A : E →L[ℝ] E)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (act : I.comp C = P.comp I)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    let X := (energyValue I).comp R.toContinuousLinearMap
    let z := R.symm (yGraphTest I ψ hs hc θ)
    X.comp A = (P.compLpL 2 volume).comp X →
      R (A z) = yGraphTest I ψ hs hc (C θ) ∧
      R (A (A z)) = yGraphTest I ψ hs hc (C (C θ)) := by
  intro X z cmp
  have move (v : E) : R (A v) = transverseMask I C P act (R v) := by
    apply energyValue_injective I inj
    rw [transverseMask_value]
    exact DFunLike.congr_fun cmp v
  have first : R (A z) = yGraphTest I ψ hs hc (C θ) := by
    rw [move, show R z = yGraphTest I ψ hs hc θ from R.apply_symm_apply _, probeGateTest I inj C P act]
  exact ⟨first, by rw [move, first, probeGateTest I inj C P act]⟩

end ThermalCrystals.Ground.LiftRegularity
