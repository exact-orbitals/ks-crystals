import ThermalCrystals.Ground.GroundLocalBudgetCover
import ThermalCrystals.ClampedCoulombEnergy

/-!
# Local budgets on a ground cell: the field budget

The field budget `F_O` of the signed transport block is the local energy of the electron-only
field, while the proved ground field budget `ground_ball_field_at_of_collar` bounds the
full restored field of nuclei and electrons. The two differ by the field of the clamped nuclei.

* `clamped_field_fold`: the field of the clamped nuclei on the supercell is the field of the
  motif on the primitive cell, folded by `θ ↦ l • θ`. It follows from `clamped_potential_fold`
  read in a physical chart.
* `ground_nuclear_field_bound`: hence the nuclear field is bounded on the torus by a constant
  independent of the supercell size and of the Green representative.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport LocalBudget

variable {Λ : Lattice}

private theorem toCell_add_field (x y : Fin 3 → ℝ) : toCell (x + y) = toCell x + toCell y := by
  funext i
  exact AddCircle.coe_add _ _ _

private theorem toCell_surjective_field : Function.Surjective toCell :=
  (IsOpenQuotientMap.piMap
    (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective

private theorem toCoord_zero_field (S : Lattice) : toCoord S 0 = 0 := by
  change S.A⁻¹.mulVec (fun i => (0 : Phys) i) = 0
  rw [show (fun i => (0 : Phys) i) = (0 : Fin 3 → ℝ) from rfl, Matrix.mulVec_zero]

/-- **The clamped field folds.** The field of the clamped nuclei of the `l`-fold supercell is
the field of the motif on the primitive cell, read at the folded point. Both Green functions
may be any representatives of the periodic Green law. -/
theorem clamped_field_fold (M : NeutralMotif Λ) (η : NeutralSmear) (l : ℕ) (hl : 1 ≤ l)
    {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (h₁ : IsPeriodicGreen Λ G₁)
    (θ : Cell) :
    neutralField (Λ.supercell l hl) G η (clampedCharges M l hl) θ =
      neutralField Λ G₁ η (motifCharges M) (l • θ) := by
  let S := Λ.supercell l hl
  obtain ⟨p, rfl⟩ := toCell_surjective_field θ
  have fold (v : Phys) :
      l • toCell (p + toCoord S v) = toCell ((l : ℝ) • p + toCoord Λ v) := by
    have eqn := congrFun (primitive_lift_fold Λ l hl (id : Cell → Cell)) v
    change l • toCell (toCoord S v) = toCell (toCoord Λ v) at eqn
    rw [toCell_add_field, nsmul_add, eqn, fold_toCell, ← toCell_add_field]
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

/-- **The nuclear field is uniformly bounded.** The field of the clamped nuclei is bounded on
the supercell torus by a constant depending only on the lattice, the motif and the smear. -/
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
