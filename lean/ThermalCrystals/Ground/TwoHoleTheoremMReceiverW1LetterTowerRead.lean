import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

/-! # Match the first receiver letter to the mixed kinetic jet -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys

set_option maxHeartbeats 1200000 in
/-- Match just the two empty values on the cutoff support. The ordered
letter law and the mixed jet then give the same cut derivative. The
exceptional set for the jet may depend on the receiver test. -/
theorem m1_tower_letter_value_of_succ {q : ℕ} (ξ : Cutoff n) (η : Cutoff 3)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (first : M1ModeLetter X Y B [] k)
    {U : List (Fin n) → List (Fin 3) → Z → H} (jet : IsMixedSobolevJet p (q+1) U)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑η) → U [] [] (x,y) = B [] (x,y))
    (v : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(v x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y)) :
    v = m1_box ξ η (U [] [k]) := by
  apply ColumnTransport.ext_of_inner_probes
  intro φ hs hc b
  let ψ := φ * ⇑η
  have sp : ContDiff ℝ ∞ ψ := hs.mul η.contDiff
  have cp : HasCompactSupport ψ := hc.mul_right
  have c : MemLp ψ 2 volume := sp.continuous.memLp_of_hasCompactSupport cp
  have mu := jet.memLp [] [] (by simp) (by simp)
  have md (i : Fin 3) := jet.memLp [] [i] (by simp) (by simp)
  have weak := topZero_outer_weakY mu md (jet.weakY [] [] (by simp) (by simp))
  have matchRow := M1ModeLetter.probe_gradient ξ η hx sx sy B k first mu base v rep
    (fun i => topZeroOuter (U [] [i])) weak hs hc b c
  rw [matchRow, topZero_outer_probe (md k) sp.continuous cp, m1_box, cutColumn_compLp,
    fiber_comp, ColumnTransport.probe_cut_comp η b c]

/-- Specialize the first-letter identification to the full receiver jet. -/
theorem m1_tower_letter_value (ξ : Cutoff n) (η : Cutoff 3)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (first : M1ModeLetter X Y B [] k)
    {U : List (Fin n) → List (Fin 3) → Z → H} (jet : IsMixedSobolevJet p 2 U)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑η) → U [] [] (x,y) = B [] (x,y))
    (v : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(v x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y)) :
    v = m1_box ξ η (U [] [k]) := by
  exact m1_tower_letter_value_of_succ (q := 1) ξ η hx sx sy B k first jet base v rep

end ThermalCrystals.Ground.LiftRegularity
