import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveEnergy
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailLaw
import ThermalCrystals.Ground.OneHoleJetLiftPairLimit

/-! # A one-sided test for arbitrary ordered gains

Test only the top differences against the exact masked graph.
The right side can include the cutoff commutator, with its original
sign. No Sobolev norm of the signed forcing is an input.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private tail_over_map from ThermalCrystals.Ground.OneHoleJetLiftLocalTailLaw
attribute [local instance] InnerProductSpace.complexToReal

section Signed

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Same difference directions and lengths on both sides. The unused
quarter of the energy pays the next value derivative. -/
def OneHoleSignedTop (I : F →L[ℝ] H) (T : ℝ) :
    ℕ → energyGraph 3 I → Column 3 H → Prop
  | 0, v, f => inner ℝ f (energyValue I v) ≤ (3/4 : ℝ)*‖v‖^2 + T
  | s+1, v, f => ∀ (j : Fin 3) (t : ℝ),
      let e := EuclideanSpace.single j (1:ℝ)
      OneHoleSignedTop I T s (energyDifference I e t v) (difference e t f)

end Signed

def oneHoleSignedTopCost (C T X Y : ℝ) : ℝ :=
  max X (Real.sqrt 2 * Real.sqrt (4*(T + C*Y^2)))

/-- At order six this gives H⁷ from the sixth differences of the
*combined* signed pairing, with the IMS column used only through H⁶.
At order two the same test closes H³. -/
theorem oneHole_signed_top_gain {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (I : F →L[ℝ] H) (s : ℕ) (v : energyGraph 3 I) (f y : Column 3 H)
    {C T X Y : ℝ} (hC : 0 ≤ C) (pair : OneHoleIMSPair I C s v f y)
    (val : OneHoleModeOrder s (energyValue I v) X)
    (loss : OneHoleModeOrder s y Y) (signed : OneHoleSignedTop I T s v f) :
    OneHoleModeOrder (s+1) (energyValue I v) (oneHoleSignedTopCost C T X Y) := by
  induction s generalizing v f y with
  | zero =>
    change ‖v‖^2 ≤ inner ℝ f (energyValue I v) + C*‖y‖^2 at pair
    change inner ℝ f (energyValue I v) ≤ (3/4 : ℝ)*‖v‖^2 + T at signed
    change ‖y‖ ≤ Y at loss
    change ‖energyValue I v‖ ≤ X at val
    have bound : ‖v‖ ≤ Real.sqrt (4*(T + C*Y^2)) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [pair,signed,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) loss 2) hC]
    rw [OneHoleModeOrder]
    refine ⟨val.trans (le_max_left _ _),fun i => energyGradient I i v,
      energyValue_gradient I v,?_⟩
    intro i
    exact ((energyGradient I i).le_opNorm v).trans
      ((mul_le_mul (energyGradient_norm_le I i) bound (norm_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_max_right _ _))
  | succ s ih =>
    refine oneHole_order_from_steps val (le_max_left _ _) ?_
    intro i h
    have next := ih _ _ _ (pair i h) (by
      rw [energyDifference_value]
      exact oneHole_order_step val i h) (oneHole_order_step loss i h) (signed i h)
    rw [energyDifference_value] at next
    exact next

end ThermalCrystals.Ground.LiftRegularity
