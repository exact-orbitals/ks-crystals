module

public import ThermalCrystals.ForceBalanceLongRangeGradient

/-! # The long-range force as a gradient -/

@[expose] public noncomputable section
open MeasureTheory
open scoped Convolution
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- The potential of all charges, smeared twice, is minus the potential energy of an electron with
the smeared pair interaction. -/
theorem GibbsCell.double_smear_configuration (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig N) (a : Fin 3 → ℝ) :
    let S := Λ.supercell l hl
    η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fullSmearChart B η x a =
      fun v => -configurationPotential M hl (symmetricSmearPair S B.green η) x (toCell (a+toCoord S v)) := by
  classical
  let _ := M.fintypeSite
  intro S
  funext v
  let q := toCell (a+toCoord S v)
  have sub (r : Phys) : toCell (a+toCoord S (v-r)) = q-toCell (toCoord S r) := by
    rw [show toCoord S (v-r) = _ from Matrix.mulVec_sub _ _ _,← add_sub_assoc]
    rfl
  change (∫ r, η.profile r * smearedPotential S B.green η (chargeList M hl x)
      (toCell (a+toCoord S (v-r)))) = _
  simp_rw [sub]
  rw [second_smear_sources S B.green_eq]
  simp [chargeList,configurationPotential,List.map_ofFn,List.sum_ofFn,Finset.sum_map_toList,Fintype.sum_prod_type,
    Function.comp_def,q,S]
  ring

/-- The long-range force on an electron is the gradient of its potential energy with the smeared
pair interaction. -/
theorem GibbsCell.restoredForce_eq_snapshot_gradient (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig N) (i : Fin N) (a : Fin 3 → ℝ) (tag : (x i).1 = toCell a) :
    let S := Λ.supercell l hl
    B.restoredForce η i x = gradient (fun v => configurationPotential M hl
      (symmetricSmearPair S B.green η) x (toCell (a+toCoord S v))) 0 := by
  rw [B.restoredForce_eq_neg_gradient η i x a tag,B.double_smear_configuration]
  simp only [gradient,fderiv_fun_neg,map_neg,neg_neg]

end ThermalCrystals.Interacting
