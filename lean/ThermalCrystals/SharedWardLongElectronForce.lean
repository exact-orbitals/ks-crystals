import ThermalCrystals.SharedWardLongPairDerivative
import ThermalCrystals.SharedWardSmoothNuclearFold
import ThermalCrystals.SharedWardNuclearMove

/-! Force restoration for the electron-only part of the periodic pair sum. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary

/-- The true gradient of the double-smoothed electronic pair Hamiltonian, with
all spectator terms eliminated, is the sum of the restored physical field and
one bounded folded primitive nuclear gradient. -/
theorem GibbsCell.long_electronic_differentiable_gradient {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ}
    {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile)
    {H : Cell → ℝ} (hH : IsPeriodicGreen Λ H) (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3))
    (a : Fin 3 → ℝ) (tag : (x i).1 = toCell a) :
    let S := Λ.supercell l hl
    let K := symmetricSmearPair S B.green η
    DifferentiableAt ℝ (fun v => orientedTagPairs K x i (toCell (a+toCoord S v))) 0 ∧
    gradient (fun v => orientedTagPairs K x i (toCell (a+toCoord S v))) 0 =
      B.restoredFieldMark η i x + smoothNuclearGradient M H η hr (l • (x i).1) := by
  intro S K
  let Q (v : Phys) := toCell (a+toCoord S v)
  let T (v : Phys) := tagPotential M hl K x i (Q v)
  let N (v : Phys) := shortNuclearPotential M hl K (Q v)
  let E (v : Phys) := orientedTagPairs K x i (Q v)
  have split : E = fun v => T v + N v := by
    funext v
    exact (sub_add_cancel _ _).symm
  obtain ⟨dt,gt⟩ := B.long_tag_differentiable_gradient η hr x i a tag
  let A := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have dn : DifferentiableAt ℝ N 0 := by
    dsimp only [N]
    rw [show shortNuclearPotential M hl K = _ from smooth_clamped_sum M hl B.green_eq η hr]
    exact (((smearedPotential_contDiff S B.green_eq _ _).comp (contDiff_const.add A.contDiff)).differentiable (by simp)).differentiableAt
  have gn : gradient N 0 = smoothNuclearGradient M H η hr (l • (x i).1) := by
    let F := S.lift (shortNuclearPotential M hl K)
    let y := fromCoord S a
    have translate : N = fun v => F (y+v) := by
      funext v
      change _ = shortNuclearPotential M hl K (toCell (toCoord S (fromCoord S a+v)))
      rw [show toCoord S (fromCoord S a+v) = toCoord S (fromCoord S a)+toCoord S v from Matrix.mulVec_add _ _ _,toCoord_fromCoord]
    have g := smooth_nuclear_gradient_fold M hl B.green_eq hH η hr y
    change gradient F y = smoothNuclearGradient M H η hr (l • toCell (toCoord S (fromCoord S a))) at g
    rw [toCoord_fromCoord,←tag] at g
    rw [translate,← g]
    unfold gradient
    rw [fderiv_comp_add_left,add_zero]
  refine ⟨show DifferentiableAt ℝ E 0 by rw [split]; exact dt.add dn,?_⟩
  change gradient E 0 = _
  rw [split,← gn,← gt]
  unfold gradient
  rw [fderiv_fun_add dt dn,map_add]

end ThermalCrystals.PhysicalBoundary
