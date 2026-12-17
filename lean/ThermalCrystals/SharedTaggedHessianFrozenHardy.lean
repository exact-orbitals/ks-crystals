import ThermalCrystals.SharedTaggedHessianHardy
import ThermalCrystals.SharedWardChartGradient

/-! Unweighted short-field control on the actual many-body graph.
Spectator poles and the finite active set can be chosen after fixing the
spectators, so a local shell cap charges the local count twice. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary.TaggedHessian
open SharedWard

theorem frozen_many_pole_hardy {ι : Type*} {n : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin (n+1))
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (u : SpaceSpinL2 S (n+1)) (hu : sectorMemH1 S u) :
    let U (z : Frozen n) y := u (chartTag S i (z,y))
    let G (L : ℂ →L[ℝ] ℝ) (z : Frozen n) y := WithLp.toLp 2 (fun j => gradient χ y j * L (U z y) +
        χ y * L (hardySectorGradient S u i j (chartTag S i (z,y))))
    ∀ᵐ z ∂frozenMeasure S n, ∀ (J : Finset ι) (a : ι → Phys) (c : ι → ℝ),
      let V y := ∑ j ∈ J,c j/‖y-a j‖
      Integrable (fun y => V y^2 * (χ y^2 * ‖U z y‖^2)) volume ∧
      (∫ y,V y^2 * (χ y^2 * ‖U z y‖^2)) ≤ 4*J.card*(∑ j ∈ J,c j^2)*
        ((∫ y,‖G Complex.reCLM z y‖^2)+(∫ y,‖G Complex.imCLM z y‖^2)) := by
  intro U G
  filter_upwards [chart_column_H1 S b i χ smooth compact inside Complex.reCLM u hu,
    chart_column_H1 S b i χ smooth compact inside Complex.imCLM u hu] with z hr hi
  intro J a c V
  obtain ⟨ri,rb⟩ := many_pole_hardy J a c _ _ hr
  obtain ⟨ii,ib⟩ := many_pole_hardy J a c _ _ hi
  let R y := V y^2 * (χ y*(U z y).re)^2
  let I y := V y^2 * (χ y*(U z y).im)^2
  have eq : (fun y => V y^2*(χ y^2*‖U z y‖^2)) = R+I := by
    funext y
    change _ = R y+I y
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only [R,I]
    ring
  change Integrable R volume at ri
  change Integrable I volume at ii
  change (∫ y,R y) ≤ 4*J.card*(∑ j ∈ J,c j^2)*(∫ y,‖G Complex.reCLM z y‖^2) at rb
  change (∫ y,I y) ≤ 4*J.card*(∑ j ∈ J,c j^2)*(∫ y,‖G Complex.imCLM z y‖^2) at ib
  rw [eq]
  refine ⟨ri.add ii,?_⟩
  rw [show (∫ y, (R+I) y) = (∫ y, R y) + ∫ y, I y from integral_add ri ii,mul_add]
  exact add_le_add rb ib

end ThermalCrystals.PhysicalBoundary.TaggedHessian
