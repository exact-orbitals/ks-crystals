module

public import ThermalCrystals.TaggedHessianHardy
public import ThermalCrystals.ForceBalanceChartGradient

/-! # Hardy's inequality in one electron

The other electrons are fixed first, and then the poles, their number and their weights may depend
on them. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Interacting.TaggedHessian
open ForceBalance

/-- **Hardy's inequality with several poles in the tagged electron.** For almost every position of
the other electrons, the integral of `(∑_j c_j / |y - a_j|)² |χ u|²` is at most `4 J ∑ c_j²` times
the squared gradient of `χ u`, for any `J` poles. -/
theorem fibre_many_pole_hardy {ι : Type*} {n : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin (n+1))
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (u : SpaceSpinL2 S (n+1)) (hu : sectorMemH1 S u) :
    let U (z : TagFibre n) y := u (chartTag S i (z,y))
    let G (L : ℂ →L[ℝ] ℝ) (z : TagFibre n) y := WithLp.toLp 2 (fun j => gradient χ y j * L (U z y) +
        χ y * L (hardySectorGradient S u i j (chartTag S i (z,y))))
    ∀ᵐ z ∂tagFibreMeasure S n, ∀ (J : Finset ι) (a : ι → Phys) (c : ι → ℝ),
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

end ThermalCrystals.Interacting.TaggedHessian
