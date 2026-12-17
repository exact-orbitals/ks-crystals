import ThermalCrystals.Ground.ColdXProbe
import ThermalCrystals.Ground.LiftReceiverTensor

/-! # Read the zero-flux root equation on a compact X test -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Read the zero-flux equation before choosing a Y chart. The symmetry
of the observation transfers one gate from the test to the kinetic term. -/
theorem probeRootResponse {n : ℕ} (X : Q →L[ℝ] H) (A : Q →L[ℝ] Q)
    (L : H →L[ℝ] H) (sym : ∀ u v, inner ℝ (L u) v = inner ℝ u (L v))
    (cmp : X.comp A = L.comp X)
    {Ω : Set (Space n)} {φ : Space n → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (sub : tsupport φ ⊆ Ω) (r : energyGraph n X) (G : Column n H)
    (law : M1ReceiverXTensor X A Ω r G 0) (z : Q) :
    let b : MemLp φ 2 volume := hx.continuous.memLp_of_hasCompactSupport cx
    inner ℝ (probe b (energyTransverse X r)) (A (A z)) =
      inner ℝ (probe b G - (1/2 : ℝ) • L (xProbeKinetic X φ hx cx r)) (X (A z)) := by
  intro b
  have gate : X (A (A z)) = L (X (A z)) := DFunLike.congr_fun cmp (A z)
  have kin : inner ℝ (L (xProbeKinetic X φ hx cx r)) (X (A z)) =
      ∑ i, inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • energyGradient X i r x)
        (X (A (A z))) := by
    rw [sym, ← gate]
    simp only [xProbeKinetic, sum_apply, comp_apply, derivativeTest, probe_apply, sum_inner]
  have eq := law φ hx cx sub z
  dsimp only at eq
  rw [← probe_apply b (0 : Column n Q), map_zero, inner_zero_left, add_zero] at eq
  rw [inner_sub_left, real_inner_smul_left, kin, probe_apply, probe_apply]
  exact eq_sub_of_add_eq eq

end ThermalCrystals.Ground.ColdGain
