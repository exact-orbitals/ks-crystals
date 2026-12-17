import ThermalCrystals.Ground.MixedSobolevIterated
import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-!
# Generic leaves for the centred gain of Theorem J (I-A′)

Two generic statements link the mixed jets of `SobolevTraceMixed.lean` to the weighted Fourier
rows of the `MixedSobolev` package (`MixedSobolevEvaluation.lean`, `MixedSobolevBessel.lean`).

* (L1) `mixed_jet_row_statement`: a scalar mixed jet of orders `(d + 3, 2)` on
  `ℝ^{2d+3} × ℝ³` is the representative of a row `g : MixedSobolev.Row d` (the Bessel-weighted
  Fourier transform, `X`-order `d + 3`, `y`-order `2`), with `‖g‖² ≤ C_d ‖J‖²_{H_X^{d+3} H_y²}` and
  the representative equal to the jointly continuous point value `mixedPointValue J` at every
  point. This is Plancherel for mixed weak derivatives (the product analogue of
  `jet_memSobolev`).
* (L2) `receiverValue_holder_statement`: the physical evaluation of an `H²(ℝ³)` receiver row is
  bounded and Hölder-1/2 at the origin only (the increment is taken against `y = 0`),
  `|v(y) − v(0)| ≤ C ‖v‖ ‖y‖^{1/2}` (from `H²(ℝ³) ⊂ C^{0,1/2}`).
-/

noncomputable section

namespace ThermalCrystals.Ground

/-- **(L1) Mixed jets are rows.** For every `d` there is `C ≥ 0` such that every scalar mixed jet
`J` of orders `(d + 3, 2)` on `ℝ^{2d+3} × ℝ³` is the representative of a weighted Fourier row
`g` with `‖g‖² ≤ C ‖J‖²_{H_X^{d+3} H_y²}`, the representative being the point value of `J` at
every point. -/
def mixed_jet_row_statement : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ J : List (Fin (2*d+3)) → List (Fin 3) →
        EuclideanSpace ℝ (Fin (2*d+3)) × EuclideanSpace ℝ (Fin 3) → ℂ,
      IsMixedSobolevJet (d + 3) 2 J →
        ∃ g : MixedSobolev.Row d, ‖g‖ ^ 2 ≤ C * mixedJetNormSq J (d + 3) 2 ∧
          ∀ z : MixedSobolev.Chart d, MixedSobolev.representative g z = mixedPointValue J z.1 z.2

/-- **(L2) Receiver values are bounded and Hölder-1/2 at the origin.** -/
def receiverValue_holder_statement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : MixedSobolev.ReceiverRow) (y : MixedSobolev.Receiver),
    ‖MixedSobolev.receiverValue v y‖ ≤ C * ‖v‖ ∧
    ‖MixedSobolev.receiverValue v y - MixedSobolev.receiverValue v 0‖ ≤
      C * ‖v‖ * ‖y‖ ^ (1/2 : ℝ)

end ThermalCrystals.Ground
