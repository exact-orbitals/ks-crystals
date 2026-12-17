import ThermalCrystals.Ground.DyadicAssembly

/-! # Second-order receiver product on the literal padded column -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- The length-two receiver Leibniz array for a fixed operator plus a scalar
profile times a second fixed operator. The input columns are not replaced
by any a.e. representative. -/
def g1AffineReceiverJet2 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A B : H →L[ℝ] H) (P : List (Fin 3) → Phys → ℝ)
    (J : List (Fin 3) → Phys → H) : List (Fin 3) → Phys → H
  | [], y => A (J [] y) + P [] y • B (J [] y)
  | [i], y => (A (J [i] y) + P [] y • B (J [i] y)) + P [i] y • B (J [] y)
  | [i,j], y =>
      (A (J [i,j] y) + P [] y • B (J [i,j] y)) +
        (P [i] y • B (J [j] y) + P [j] y • B (J [i] y) + P [i,j] y • B (J [] y))
  | _ :: _ :: _ :: _, _ => 0

/-- Both receiver weak steps are tested against the same exact input
Sobolev jet through order two. Only scalar smoothness is used. -/
def g1_affine_receiver_jet2_statement : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {U : Set Phys}, IsOpen U →
    ∀ (A B : H →L[ℝ] H) (P : List (Fin 3) → Phys → ℝ),
    (∀ w, w.length ≤ 2 → ContDiffOn ℝ ∞ (P w) U) →
    (∀ w, w.length ≤ 2 → ∃ C : ℝ, ∀ y ∈ U, |P w y| ≤ C) →
    (∀ w, w.length < 2 → ∀ y ∈ U, ∀ i,
      fderiv ℝ (P w) y (EuclideanSpace.single i 1) = P (i :: w) y) →
    ∀ (J : List (Fin 3) → Phys → H),
    IsHilbertSobolevJetOn U 2 J → IsHilbertSobolevJetOn U 2 (g1AffineReceiverJet2 A B P J)

end ThermalCrystals.Ground
