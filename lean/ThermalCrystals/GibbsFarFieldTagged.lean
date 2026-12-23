module

public import ThermalCrystals.GibbsFarField
public import ThermalCrystals.TaggedHessianPositionSplit
public import ThermalCrystals.GibbsShortRangeLocalization

/-! The smeared potential of a configuration, and the Coulomb energy after one electron is moved.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-! ## The relocation difference of the smeared Coulomb energy -/

theorem doubleSmearPotential_chargeList_configuration {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (G : Cell → ℝ) (η : NeutralSmear) (x : SectorConfig (M.q*l^3)) (θ : Cell) :
    doubleSmearPotential (Λ.supercell l hl) G η (chargeList M hl x) θ =
      -configurationPotential M hl (symmetricSmearPair (Λ.supercell l hl) G η) x θ := by
  classical
  let _ := M.fintypeSite
  simp [doubleSmearPotential, chargeList, configurationPotential, List.map_ofFn, List.sum_ofFn,
    Finset.sum_map_toList, Fintype.sum_prod_type, Function.comp_def]
  ring

theorem coulomb_update_eq_moveTag {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) (G : Cell → ℝ)
    (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) (r : Cell × Fin 2) :
    coulomb M l hl G (Function.update x i r) = coulomb M l hl G (moveTag x i r.1) := by
  have h : ∀ j, (Function.update x i r j).1 = (moveTag x i r.1 j).1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [moveTag]
    · simp [moveTag, Function.update_of_ne hj]
  simp only [coulomb, h]

end ThermalCrystals.Interacting
