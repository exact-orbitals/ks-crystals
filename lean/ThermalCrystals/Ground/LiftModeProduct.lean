import ThermalCrystals.Ground.LiftModeTerms
import ThermalCrystals.Ground.PhysicalSecondTagSourceHardy

/-! # Product tests on the varying energy graph -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Product tests to be identified on the actual chart. The
ordinary external source Y is already gated. Its y test carries η.
The last three terms retain the order of the receiver letters. -/
def M1ModeProduct (κ c : ℝ) (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (A : E →L[ℝ] E) (η : Cutoff 3) (j : Fin 3) (Ω : Set (Space n))
    (W : Column n E) (T : List (Fin n) → Space n → Column 3 H)
    (Y d h : Column n (Column 3 H)) (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u uj uk : Column n (Column 3 Q)) : Prop :=
  ∀ (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ), tsupport φ ⊆ Ω →
    let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
    ∀ (ψ : Phys → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q),
      let z := R.symm (yGraphTest I ψ hs hc θ)
      let v := R (A z)
      let a := energyTransverse I v
      inner ℝ (probe b W) (A (A z)) =
        inner ℝ (probe b Y) (cutColumn η (energyValue I v)) +
        inner ℝ (m1ModeKinetic κ c T φ) (energyValue I v) +
        inner ℝ (probe b d) (energyGradient I j (cutEnergy I η v)) +
        inner ℝ (probe b h) (m1ChartTest I η v) -
        inner ℝ (secondTagFormAction B₂ (probe b u)) a -
        inner ℝ (secondTagFormAction Bk (probe b uj)) a -
        inner ℝ (secondTagFormAction Bj (probe b uk)) a

end ThermalCrystals.Ground.LiftRegularity
