module

public import ThermalCrystals.Defs

/-! # The Laplacian of `|x|²` -/

@[expose] public section

open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Laplacian Topology InnerProductSpace

namespace ThermalCrystals

/-- The Laplacian of `|x|²` on `ℝ³` is `6`. -/
theorem laplacian_norm_sq_phys (x : Phys) :
    Δ (fun z : Phys => ‖z‖ ^ 2) x = 6 := by
  let I : Phys →L[ℝ] (Phys →L[ℝ] ℝ) := innerSL ℝ (E := Phys)
  let L := I + I
  have hL : fderiv ℝ (fun z : Phys => ‖z‖ ^ 2) = L := by
    funext z
    simp [I, L, fderiv_norm_sq_apply, two_smul]
  have hb (i : Fin 3) : I (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 1 := by
    change ⟪(EuclideanSpace.single i 1 : Phys), EuclideanSpace.single i 1⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq]
    simp
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hL, ContinuousLinearMap.fderiv, EuclideanSpace.basisFun_apply,
    L, add_apply, hb]
  norm_num

end ThermalCrystals
