import ThermalCrystals.Ground.LiftPhysicalDriftSource
import ThermalCrystals.Ground.LiftEnergyTests

/-! # Weak column bounds used by both physical graphs and the pole estimate

The two derivative budgets and the difference rule need only Hilbert
columns. In particular the pole estimate can be checked independently
of the physical row and its field moment estimates.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_smul from ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Cost of the first weak derivatives, without a charge for the value. -/
def OneHoleGradient (u : Column 3 H) (B : ℝ) : Prop :=
  ∃ g : Fin 3 → Column 3 H, HasHilbertWeakGradientN u (fun i => g i) ∧
    ∀ i, ‖g i‖ ≤ B

private theorem source_sub (f g : Column n H) (df dg : Fin n → Column n H)
    (hf : HasHilbertWeakGradientN f (fun i => df i))
    (hg : HasHilbertWeakGradientN g (fun i => dg i)) :
    HasHilbertWeakGradientN (f-g : Column n H) (fun i => (df i-dg i : Column n H)) := by
  apply (weakGradient_iff_tests _ _).mpr
  intro φ hd hc e
  have x := (weakGradient_iff_tests _ _).mp hf φ hd hc e
  have y := (weakGradient_iff_tests _ _).mp hg φ hd hc e
  simp only [map_sub,smul_sub,Finset.sum_sub_distrib]
  linear_combination (norm := abel) x - y

/-- Only the second derivative costs enter the third graph. -/
def OneHoleHessian (f : Column n H) (B : ℝ) : Prop :=
  ∃ (g : Fin n → Column n H) (p : Fin n → Fin n → Column n H),
    HasHilbertWeakGradientN f (fun i => g i) ∧
    (∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) ∧ ∀ i j, ‖p i j‖ ≤ B

theorem oneHole_difference_weak (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun i => g i)) (e : Space n) (h : ℝ) :
    HasHilbertWeakGradientN (difference e h f) (fun i => difference e h (g i)) :=
  gradient_smul h⁻¹ (source_sub _ _ (fun i => translate (h • e) (g i)) g
    (weakGradient_translate f g weak (h • e)) weak)

end ThermalCrystals.Ground.LiftRegularity
