module

public import ThermalCrystals.Ground.AngularMaskedEstimate
public import ThermalCrystals.Ground.ConormalSourceOrders

/-! # Higher conormal words on a common narrower spectator test domain -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The formal adjoints preserve each compact scalar test's support and leave the
spectator vector fixed, so agreement on a smaller spectator domain passes to every word. -/
theorem conormalTransportedSource_local {P : Type*} {S T : (Phys → ℝ) → P → ℂ} {U : Set Phys}
    (D : P → Prop) (equal : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U →
      ∀ f, D f → S φ f=T φ f) (word : List ConormalGenerator) (φ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ) (inside : tsupport φ ⊆ U)
    (f : P) (mem : D f) : conormalTransportedSource S word φ f=conormalTransportedSource T word φ f := by
  induction word generalizing φ with
  | nil => exact equal φ smooth compact inside f mem
  | cons V w ih =>
    apply congrArg Neg.neg
    exact ih _ (V.adjointTest_smooth smooth) (compact.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support φ))
      ((V.adjointTest_support φ).trans inside)

end ThermalCrystals.Ground.ColumnRegularity
