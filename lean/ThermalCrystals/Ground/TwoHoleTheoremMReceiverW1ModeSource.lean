import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Squared
import ThermalCrystals.Ground.LiftModeTensor
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Form

/-! # Scalar product tests of the external G1 term -/

noncomputable section
open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private split_x from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose

variable {n p : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem source_test_pair (η : Cutoff 3) (u v : Column 3 H)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (a : H)
    (rep : ⇑v =ᵐ[volume] fun y => ψ y • a) :
    inner ℝ (cutColumn η u) v = inner ℝ (yProbe (⇑η * ψ) u) a := by
  have hi := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (η.continuous.mul hs.continuous) hc.mul_left
  rw [cutColumn_symmetric,L2.inner_def]
  change _ = (innerSLFlip ℝ a) (∫ y, (⇑η * ψ) y • u y)
  rw [← (innerSLFlip ℝ a).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [cutColumn_ae η v,rep] with y e h
  rw [e,h,smul_smul]
  change inner ℝ (u y) ((η y * ψ y) • a) = inner ℝ ((η y * ψ y) • u y) a
  rw [real_inner_smul_right,real_inner_smul_left]

private theorem source_probe_second {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 U) {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (cφ : HasCompactSupport φ) (b : MemLp φ 2 volume)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j k : Fin 3) :
    yProbe ψ ⇑(probe b (topZeroSlices (U [] [j,k]))) =
      yProbe (yTestDerivative k (yTestDerivative j ψ)) ⇑(probe b (topZeroSlices (U [] []))) := by
  let Z := fun v => probe b (topZeroSlices (U [] v))
  have weak (v : List (Fin 3)) (hv : v.length < 2) :
      HasHilbertWeakGradientN (Z v) (fun i => Z (i::v)) := by
    have eq (a : List (Fin 3)) (ha : a.length ≤ 2) :
        Z a = (probe (H := H) b).compLpL 2 volume (topZeroOuter (U [] a)) :=
      split_x (jet.memLp [] a (by simp) ha) hφ.continuous cφ
    have cases' (i : Fin 3) := eq (i::v) (by simpa using hv)
    rw [eq v hv.le]
    simp_rw [cases']
    exact weakGradient_fiber (probe (H := H) b) (topZeroOuter (U [] v)) (fun i => topZeroOuter (U [] (i::v)))
      (topZero_outer_weakY (jet.memLp [] v (by simp) hv.le)
        (fun i => jet.memLp [] (i::v) (by simp) (by simpa using hv))
        (jet.weakY [] v (by simp) hv))
  change yProbe ψ (Z [j,k]) = yProbe (yTestDerivative k (yTestDerivative j ψ)) (Z [])
  rw [yProbe_first (weak [] (by simp)) _ (yTestDerivative_smooth j hs) (hc.fderiv_apply ℝ _) k,
    yProbe_first (weak [k] (by simp)) ψ hs hc j,neg_neg]

end ThermalCrystals.Ground.LiftRegularity
