module

public import ThermalCrystals.NeutralField

/-! # The electric field of smeared charges -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Interacting

/-- The gradient of the potential of smeared charges is minus their electric field. -/
theorem smeared_chart_gradient (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (a : Fin 3 → ℝ) (v : Phys) :
    gradient (fun r => smearedPotential S G η X (toCell (a+toCoord S r))) v =
      -neutralField S G η X (toCell (a+toCoord S v)) := by
  let F := smearedPotential S G η X ∘ toCell
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  let D := fderiv ℝ F (a + T v)
  have hf : DifferentiableAt ℝ F (a + T v) :=
    (smearedPotential_contDiff S hG η _).differentiable (by simp) _
  have hchain : fderiv ℝ (fun r => smearedPotential S G η X (toCell (a+toCoord S r))) v = D.comp T := by
    change fderiv ℝ (F ∘ fun r => a + T r) v = D.comp T
    exact (hf.hasFDerivAt.comp v (T.hasFDerivAt.const_add a)).fderiv
  rw [neutralField_toCell, neg_neg]
  ext i
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, hchain]
  change D (T (EuclideanSpace.basisFun (Fin 3) ℝ i)) = _
  have col : T (EuclideanSpace.basisFun (Fin 3) ℝ i) = fun j => S.A⁻¹ j i := by
    rw [EuclideanSpace.basisFun_apply]
    change S.A⁻¹.mulVec (Pi.single i 1) = _
    exact Matrix.mulVec_single_one _ _
  rw [col]
  have split : (fun j => S.A⁻¹ j i) = ∑ j, S.A⁻¹ j i • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [split, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

end ThermalCrystals.Interacting
