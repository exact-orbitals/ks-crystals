module

public import ThermalCrystals.TaggedHessianShortTagCost

/-! The smeared potential of a configuration does not depend on the labelling of the electrons. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier ForceBalance

/-- Relabelling the electrons permutes the list of charges. -/
theorem chargeList_perm {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (x : Fin (M.q*l^3) → Cell × Fin 2) (σ : Equiv.Perm (Fin (M.q*l^3))) :
    (chargeList M hl (x ∘ σ)).Perm (chargeList M hl x) := by
  unfold chargeList
  exact List.Perm.append_left _ (Equiv.Perm.ofFn_comp_perm σ (fun i => ((-1 : ℝ), (x i).1)))

/-- The smeared potential is invariant under relabelling the electrons. -/
theorem fullSmearChart_perm {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (x : Fin (M.q*l^3) → Cell × Fin 2)
    (σ : Equiv.Perm (Fin (M.q*l^3))) (c : Fin 3 → ℝ) :
    fullSmearChart B η (x ∘ σ) c = fullSmearChart B η x c := by
  have h : smearedCharge (Λ.supercell l hl) η (chargeList M hl (x ∘ σ)) =
      smearedCharge (Λ.supercell l hl) η (chargeList M hl x) := by
    funext θ
    unfold smearedCharge
    exact ((chargeList_perm M hl x σ).map _).sum_eq
  funext v
  unfold fullSmearChart smearedPotential
  rw [h]

end ThermalCrystals.Interacting
