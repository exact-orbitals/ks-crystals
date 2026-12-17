import ThermalCrystals.Ground.LiftDriftCommutator

/-! # The differentiated radial drift has precisely its ordered Leibniz terms -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground

private abbrev LiftE (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private sum_memLp splits_length from ThermalCrystals.Ground.HilbertSobolevCutoff

/-- Complete weak derivative jet of an individual drift times gradient component, including
the top radial Hardy endpoint. No off-origin derivative equation or weighted integrability
assumption remains. The dimension is exactly 2k+3 and k can be zero. -/
theorem liftDrift_gradient_product (k : ℕ) {J : List (Fin (2*k+3)) → LiftE (2*k+3) → H}
    (jet : IsHilbertSobolevJet (k+3) J) {profile : ℝ → H}
    (radial : J [] =ᵐ[volume] fun x => profile ‖x‖) (κ : ℝ) (j i : Fin (2*k+3)) :
    IsHilbertSobolevJet (k+2)
      (chartCutoffJet (liftDriftComponent κ j) (fun w => J (w++[i]))) := by
  have component := jet.from_component (i := k+2) [i] (by simp)
  apply component.puncturedProduct (by omega) (fun x hx => liftDriftComponent_smooth κ j hx)
  intro w hw
  unfold chartCutoffJet
  apply sum_memLp
  intro t ht
  exact liftDriftTerm_memLp k jet radial κ j t.1 t.2 i ((splits_length ht).le.trans hw)

end ThermalCrystals.Ground
