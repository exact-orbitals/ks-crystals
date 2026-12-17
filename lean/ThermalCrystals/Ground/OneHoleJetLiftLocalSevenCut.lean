import ThermalCrystals.Ground.OneHoleJetLiftLocalSixGain
import ThermalCrystals.Ground.OneHoleJetLiftRegularCut
import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveCut

/-! # A common cutoff bound for two successive lifted graphs

Take all ordered derivatives of the fixed cutoff through order s+2.
The first derivative of the graph value costs the last order on the
padded jet. The diagonal second derivative costs the last cutoff order.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n s : ℕ} {φ : Cutoff n} {D B : ℝ}

/-- The bound includes the second derivatives in the commutator. -/
def OneHoleLiftCap (s : ℕ) (φ : Cutoff n) (D : ℝ) : Prop := OneHoleLocalCap (s+2) φ D

theorem oneHole_lift_cap_exists (s : ℕ) (φ : Cutoff n) :
    ∃ D : ℝ, OneHoleLiftCap s φ D :=
  let ⟨D,_,cap⟩ := oneHole_local_cap (s+2) φ
  ⟨D,cap⟩

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem oneHole_lift_order_cut (cap : OneHoleLiftCap s φ D) {u : Column n H}
    (paid : OneHoleModeOrder s u B) :
    OneHoleModeOrder s (cutColumn φ u) (2^s*(D*B)) := by
  unfold OneHoleLiftCap at cap
  exact oneHole_local_order_cut (oneHole_cap_down (oneHole_cap_down cap)) paid

def oneHoleChartOrderCost (n s : ℕ) (D B : ℝ) :=
  let Y := (2:ℝ)^s*(D*B)
  (n:ℝ)*(Y + |(1/2:ℝ)| * Y)

theorem oneHole_lift_order_chart (I : F →L[ℝ] H) (w : energyGraph n I)
    {J : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet (s+1) J)
    (cost : ∀ a, a.length ≤ s+1 → ‖jetColumn (J a)‖ ≤ B)
    (val : jetColumn (J []) = energyValue I w)
    (gr : ∀ i, jetColumn (J [i]) = energyGradient I i w)
    (cap : OneHoleLiftCap s φ D) :
    OneHoleModeOrder s (chartError I φ w) (oneHoleChartOrderCost n s D B) := by
  unfold OneHoleLiftCap at cap
  rw [OneHoleLocalCap] at cap
  unfold chartError oneHoleChartOrderCost
  apply oneHole_order_sum
  intro i
  have dc := cap.2 i
  have low := oneHole_cap_down dc
  rw [OneHoleLocalCap] at dc
  rw [← val,← gr i]
  exact oneHole_order_plus
    (oneHole_local_order_cut low (oneHole_order_of_jet jet cost s [i] (by simp)))
    (oneHole_order_scale
      (oneHole_local_order_cut (dc.2 i) (oneHole_order_of_jet jet cost s [] (by simp))) (1/2))

end ThermalCrystals.Ground.LiftRegularity
