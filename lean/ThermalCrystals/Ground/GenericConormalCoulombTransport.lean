import ThermalCrystals.Ground.GenericConormalFlowDerivative
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Dilation and rotation of the kinetic and Coulomb parts of the tag equation -/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

/-- Test-side kinetic and pole action in the physical tag dimension three. -/
def tagCoulombTest (Z : ℝ) (φ : Phys → ℝ) (x : Phys) :=
  -(1/2 : ℝ)*Laplacian.laplacian φ x - (Z/‖x‖)*φ x

theorem dilation_laplacian {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (x : Phys) :
    Laplacian.laplacian (fun y => φ (s • y)) x = s^2*Laplacian.laplacian φ (s • x) := by
  let b := stdOrthonormalBasis ℝ Phys
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    iteratedFDeriv_comp_const_smul s (hφ.of_le (by simp : (2:ℕ) ≤ (∞:WithTop ℕ∞))),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem rotation_laplacian {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (L : Phys ≃ₗᵢ[ℝ] Phys) (x : Phys) :
    Laplacian.laplacian (φ ∘ L) x = Laplacian.laplacian φ (L x) := by
  let b := stdOrthonormalBasis ℝ Phys
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (φ ∘ L) b,laplacian_eq_iteratedFDeriv_orthonormalBasis φ (b.map L)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show φ ∘ L = φ ∘ (L.toContinuousLinearEquiv.toContinuousLinearMap : Phys →L[ℝ] Phys) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hφ _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem dilation_tag_identity {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (Z t : ℝ) (x : Phys) :
    Real.exp (-3*t)*tagCoulombTest (Real.exp t*Z) φ (Real.exp (-t) • x) =
      Real.exp (-t)*tagCoulombTest Z (fun y => φ (Real.exp (-t) • y)) x := by
  let s := Real.exp (-t)
  have hs : 0 < s := Real.exp_pos _
  have h₁ : Real.exp (-3*t) = s^3 := by
    rw [show -3*t = (3:ℕ)*(-t) by push_cast; ring,Real.exp_nat_mul]
  have h₂ : Real.exp t = s⁻¹ := by simp [s,Real.exp_neg]
  simp only [tagCoulombTest,dilation_laplacian hφ,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos (-t)),h₁,h₂]
  change s^3*(-(1/2:ℝ)*Laplacian.laplacian φ (s • x)-(s⁻¹*Z/(s*‖x‖))*φ (s • x)) =
    s*(-(1/2:ℝ)*(s^2*Laplacian.laplacian φ (s • x))-(Z/‖x‖)*φ (s • x))
  by_cases hx : ‖x‖ = 0
  · simp [hx]; ring
  · field_simp [hs.ne',hx]

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]


end
end ThermalCrystals.Ground.ColumnEngine
