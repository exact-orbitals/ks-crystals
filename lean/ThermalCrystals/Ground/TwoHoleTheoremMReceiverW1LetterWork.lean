import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.LiftModeTensor
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Form
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Squared
import ThermalCrystals.Ground.LiftWeightedIMS

/-! # X work of the first receiver letter on the actual squared test -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff Topology ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n : ℕ} {Q E H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The compact product identity before the X cutoff. w already
contains the receiver cutoff and the padded X cutoff. The form test
retains two gates on the left. Bₖ acts on the once-gated u only. -/
def M1LetterProduct (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (J : E →L[ℝ] Column 3 H) (A : E →L[ℝ] E) (Ω : Set (Space n)) (w : energyGraph n J)
    (G : Column n (Column 3 H)) (Bₖ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u : Column n (Column 3 Q)) : Prop :=
  ∀ (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ Ω →
    let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
    ∀ (ψ : Phys → ℝ) (hy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ) (θ : Q),
      let z := R.symm (yGraphTest I ψ hy cy θ)
      inner ℝ (probe b (energyTransverse J w)) (A (A z)) +
        (1/2:ℝ) * (∑ i, inner ℝ
          (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • energyGradient J i w x)
          (J (A (A z)))) =
      inner ℝ (probe b G) (J (A z)) -
        inner ℝ (secondTagFormAction Bₖ (probe b u)) (energyTransverse I (R (A z)))

set_option maxHeartbeats 1050000 in
/-- Separate the true varying graph using compact y tests, with
the X kinetic contribution on the left throughout. -/
theorem m1_letter_tensor (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (J : E →L[ℝ] Column 3 H) (A : E →L[ℝ] E) (Ω : Set (Space n)) (w : energyGraph n J)
    (G : Column n (Column 3 H)) (Bₖ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u : Column n (Column 3 Q)) (law : M1LetterProduct I R J A Ω w G Bₖ u) :
    let V := (energyTransverse I).comp R.toContinuousLinearMap
    M1ReceiverXTensor J A Ω w G (-((m1FormFlux V Bₖ).compLpL 2 volume u)) := by
  intro V φ hs hc sub z
  let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  let D := fun i => ∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • energyGradient J i w x
  let F := probe b (energyTransverse J w) + (1/2:ℝ) • J.adjoint (∑ i, D i)
  let S := -((m1FormFlux V Bₖ).compLpL 2 volume u)
  have left (t : E) : inner ℝ F t =
      inner ℝ (probe b (energyTransverse J w)) t + (1/2:ℝ) * ∑ i, inner ℝ (D i) (J t) := by
    exact (inner_add_left _ _ _).trans (congrArg (HAdd.hAdd _)
      ((real_inner_smul_left _ _ _).trans (congrArg (HMul.hMul _)
        ((adjoint_inner_left _ _ _).trans (sum_inner _ _ _)))))
  have right (t : E) : inner ℝ (probe b S) t =
      -inner ℝ (secondTagFormAction Bₖ (probe b u)) (energyTransverse I (R t)) := by
    simp only [S,map_neg,probe_fiber,m1FormFlux,comp_apply,inner_neg_left,adjoint_inner_left]
    <;> rfl
  have all : ∀ t, inner ℝ F (A (A t)) = inner ℝ (probe b G) (J (A t)) +
      inner ℝ (probe b S) (A t) := by
    apply mode_separate I R J A
    intro ψ hy cy θ t
    exact (left _).trans ((law φ hs hc sub ψ hy cy θ).trans
      ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) (right _).symm)))
  have atz := all z
  rw [left] at atz
  simp only [probe_apply] at atz
  exact atz

end ThermalCrystals.Ground.LiftRegularity
