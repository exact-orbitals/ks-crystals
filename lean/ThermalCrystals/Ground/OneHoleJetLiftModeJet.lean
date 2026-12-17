import ThermalCrystals.Ground.OneHoleJetLiftModeOrder
import ThermalCrystals.Ground.OneHoleJetLiftRegaugeBudget

/-! # Read a projected order as an actual jet before changing gauge -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private join_jet join_jet_valid from ThermalCrystals.Ground.OneHoleJetLiftRegaugeBudget

/-- Choose representatives with the exact original column at order zero. -/
theorem oneHole_mode_order_jet {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s : ℕ) (u : Column n H) {B : ℝ} (paid : OneHoleModeOrder s u B) :
    ∃ J : List (Fin n) → Space n → H, IsHilbertSobolevJet s J ∧ J [] = ⇑u ∧
      ∀ w : List (Fin n), w.length ≤ s → ‖jetColumn (J w)‖ ≤ B := by
  induction s generalizing u with
  | zero =>
    change ‖u‖ ≤ B at paid
    refine ⟨fun _ => ⇑u,⟨fun _ _ => Lp.memLp u,fun _ h => (Nat.not_lt_zero _ h).elim⟩,
      rfl,fun _ _ => ?_⟩
    simpa [jetColumn,Lp.memLp] using paid
  | succ s ih =>
    rw [OneHoleModeOrder] at paid
    obtain ⟨cap,g,w,d⟩ := paid
    choose V jet root cost using fun i => ih (g i) (d i)
    have first : HasHilbertWeakGradientN u (fun i => V i []) := by
      simp only [root]
      exact w
    have b : ‖jetColumn (⇑u)‖ ≤ B := by simpa [jetColumn,Lp.memLp] using cap
    have doneJet := join_jet_valid V (Lp.memLp u) first jet b cost
    exact ⟨join_jet (⇑u) V,doneJet.1,by simp [join_jet],doneJet.2⟩

end ThermalCrystals.Ground.LiftRegularity
