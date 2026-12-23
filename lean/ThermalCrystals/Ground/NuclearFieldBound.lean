module

public import ThermalCrystals.Ground.BallCover
public import ThermalCrystals.ClampedCoulombEnergy
public import ThermalCrystals.CellCoordinates

/-!
# The field of the nuclei

The field of the smeared nuclei of the `l`-fold supercell at a point `θ` is the field of the
nuclei of one primitive cell at the point `l • θ`. It is therefore bounded on the torus by a
constant that does not depend on the size of the supercell. This bounds the difference between the
field of the electrons alone and the field of all charges.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport LocalEnergy

variable {Λ : Lattice}

private theorem toCoord_zero_field (S : Lattice) : toCoord S 0 = 0 := by
  change S.A⁻¹.mulVec (fun i => (0 : Phys) i) = 0
  rw [show (fun i => (0 : Phys) i) = (0 : Fin 3 → ℝ) from rfl, Matrix.mulVec_zero]

/-- **The field of the nuclei on a supercell.** The field of the nuclei of the `l`-fold supercell
is the field of the nuclei of one primitive cell at the point `l • θ`, for any periodic Green
functions of the two lattices. -/
theorem clamped_field_fold (M : NeutralMotif Λ) (η : NeutralSmear) (l : ℕ) (hl : 1 ≤ l)
    {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (h₁ : IsPeriodicGreen Λ G₁)
    (θ : Cell) :
    neutralField (Λ.supercell l hl) G η (clampedCharges M l hl) θ =
      neutralField Λ G₁ η (motifCharges M) (l • θ) := by
  let S := Λ.supercell l hl
  obtain ⟨p, rfl⟩ := toCell_surjective θ
  have fold (v : Phys) :
      l • toCell (p + toCoord S v) = toCell ((l : ℝ) • p + toCoord Λ v) := by
    have eqn := congrFun (primitive_lift_fold Λ l hl (id : Cell → Cell)) v
    change l • toCell (toCoord S v) = toCell (toCoord Λ v) at eqn
    rw [toCell_add, nsmul_add, eqn, fold_toCell, ← toCell_add]
  have chart : (fun v : Phys => smearedPotential S G η (clampedCharges M l hl)
        (toCell (p + toCoord S v))) =
      fun v : Phys => smearedPotential Λ G₁ η (motifCharges M)
        (toCell ((l : ℝ) • p + toCoord Λ v)) := by
    funext v
    exact (congrFun (clamped_potential_fold M η l hl hG h₁) (toCell (p + toCoord S v))).trans
      (congrArg (smearedPotential Λ G₁ η (motifCharges M)) (fold v))
  have hS := smeared_chart_gradient S hG η (clampedCharges M l hl) p 0
  have hΛ := smeared_chart_gradient Λ h₁ η (motifCharges M) ((l : ℝ) • p) 0
  rw [chart, hΛ, neg_inj] at hS
  rw [toCoord_zero_field, add_zero] at hS
  rw [toCoord_zero_field, add_zero, ← fold_toCell] at hS
  exact hS.symm

/-- **The field of the nuclei is uniformly bounded** by a constant that depends only on the
lattice, the nuclei and the smearing. -/
theorem ground_nuclear_field_bound (M : NeutralMotif Λ) (η : NeutralSmear) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ),
      IsPeriodicGreen (Λ.supercell l hl) G → ∀ θ : Cell,
        ‖neutralField (Λ.supercell l hl) G η (clampedCharges M l hl) θ‖ ≤ B := by
  obtain ⟨G₁, h₁, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (neutralField_continuous Λ h₁ η (motifCharges M)).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun l hl G hG θ => ?_⟩
  rw [clamped_field_fold M η l hl hG h₁ θ]
  exact (hB _ (mem_univ _)).trans (le_max_left _ _)

end ThermalCrystals.Ground
