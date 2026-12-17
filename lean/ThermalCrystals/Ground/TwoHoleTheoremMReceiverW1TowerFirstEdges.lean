import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstApply
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedGraph

/-! # Two projected Q edges and the true paired graph value -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity AxisBootstrap
attribute [local instance] InnerProductSpace.complexToReal

variable {H Q E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} {b ε κ A : ℝ} {U : List (Fin 3) → Chart d → H}
local notation "N" => (2*d+3)

open private firstLift_seed_cut from ThermalCrystals.Ground.FirstLiftSeedLetter
open private firstLift_seed_cut_mem from ThermalCrystals.Ground.FirstLiftSeedColumn

/-- A single choice of preimages precedes both differentiations and all
scalar tests. The readout uses the final y cutoff only after projection. -/
def M1WindowFormRead (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (χ : Cutoff N) (ξ η : Cutoff 3) (Ω : Set Phys) (j k : Fin 3)
    (q : List (Fin 3) → Chart d → Q)
    (v : energyGraph N ((energyValue I).comp R.toContinuousLinearMap)) : Prop :=
  let J := (energyValue I).comp R.toContinuousLinearMap
  ∀ {φ : PartialWaveSpace d → ℝ} (s : Continuous φ) (c : HasCompactSupport φ),
    let p : MemLp φ 2 volume := s.memLp_of_hasCompactSupport c
    let u := fun w => probe p (topZeroSlices (m1LetterCut χ ξ (q w)))
    let g := fun w i => probe p (topZeroSlices
      (m1LetterEdge χ ξ (q w) (fun t => q (t::w)) i))
    (∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (u w) (fun i => g w i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ Ω → g w i y = u (i::w) y) ∧
    (∀ w : List (Fin 3), w.length ≤ 2 →
      cutColumn η (u w) = probe p (topZeroSlices (m1LetterCut χ η (q w)))) ∧
    energyTransverse I (R (probe p (energyTransverse J v))) = cutColumn η (u [j,k])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Read the two weak Q derivatives from the ordered seed. The last
column follows by evaluation injectivity on the same energy graph. -/
theorem FirstLiftOrdered.m1_window_project (src : FirstLiftOrdered d b b ε κ A U)
    (I : Q →L[ℝ] H) (inj : Function.Injective I) (R : E ≃L[ℝ] energyGraph 3 I)
    (χ : Cutoff N) (ξ η : Cutoff 3)
    (sx : tsupport (⇑χ) ⊆ ball 0 (b/2)) (sy : tsupport (⇑ξ) ⊆ ball 0 (b/2))
    (inside : tsupport (⇑η) ⊆ ball 0 (b/2)) {Ω : Set Phys}
    (ho : IsOpen Ω) (sub : tsupport (⇑η) ⊆ Ω) (flat : ∀ y ∈ Ω, ξ y = 1) (j k : Fin 3)
    (q : List (Fin 3) → Chart d → Q)
    (forms : ∀ w : List (Fin 3), w.length ≤ 2 →
      MemLp (q w) 2 (volume.restrict (ball 0 (b/2))) ∧
      (fun z => I (q w z)) =ᵐ[volume.restrict (ball 0 (b/2))] U w)
    (mjk : MemLp (m1LetterCut χ η (U [j,k])) 2 volume) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    ∀ v : energyGraph N J, energyValue J v = topZeroSlices (m1LetterCut χ η (U [j,k])) →
      M1WindowFormRead I R χ ξ η Ω j k q v := by
  intro J v value
  have cut (w : List (Fin 3)) (hw : w.length ≤ 2) :
      MemLp (m1LetterCut χ ξ (q w)) 2 volume :=
    firstLift_seed_cut_mem χ ξ sx sy (forms w hw).1
  have read := firstLift_seed_cut I χ η sx inside (forms [j,k] (by simp)).1
    (forms [j,k] (by simp)).2 mjk
  unfold M1WindowFormRead
  intro J' φ s c p u g
  have changeCut (w : List (Fin 3)) (hw : w.length ≤ 2) :
      cutColumn η (u w) = probe p (topZeroSlices (m1LetterCut χ η (q w))) :=
    (m1_seed_form_cut χ ξ η (fun y hy => flat y (sub hy)) p (q w) (cut w hw)).2
  refine ⟨?_,changeCut,?_⟩
  · intro w hw
    have short : w.length < 2 := by rcases hw with rfl | rfl <;> simp
    have next (t : Fin 3) : (t::w).length ≤ 2 := by simp only [List.length_cons]; omega
    obtain ⟨mu,me,weak,_⟩ := src.seed_form_difference I inj w short (q w) (fun t => q (t::w))
      (forms w short.le).1 (fun t => (forms _ (next t)).1)
      (forms w short.le).2 (fun t => (forms _ (next t)).2) χ ξ sx sy
    exact m1_seed_form_column χ ξ ho flat s c (q w) (fun t => q (t::w)) mu me weak
      (fun t => cut _ (next t))
  · rw [changeCut [j,k] (by simp)]
    exact m1_seed_form_read I inj R (firstLiftFluxRow χ η (q [j,k]))
      (firstLiftFluxRow χ η (U [j,k])) read p v value

end ThermalCrystals.Ground
