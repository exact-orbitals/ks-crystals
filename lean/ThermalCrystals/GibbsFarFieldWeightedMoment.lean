import ThermalCrystals.SharedTaggedHessianShortTagCost

/-! # Permutation invariance of the configuration field

Relabelling the electrons permutes the physical charge list, so the smeared
configuration field in every chart is unchanged.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic SharedWard

/-- Relabelling the electrons permutes the physical charge list. -/
theorem chargeList_perm {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (x : Fin (M.q*l^3) → Cell × Fin 2) (σ : Equiv.Perm (Fin (M.q*l^3))) :
    (chargeList M hl (x ∘ σ)).Perm (chargeList M hl x) := by
  unfold chargeList
  exact List.Perm.append_left _ (Equiv.Perm.ofFn_comp_perm σ (fun i => ((-1 : ℝ), (x i).1)))

/-- The smeared configuration field in every chart is invariant under
relabelling the electrons. -/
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

end ThermalCrystals.PhysicalBoundary
