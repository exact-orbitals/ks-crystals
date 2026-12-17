import ThermalCrystals.Ground.LiftJointMatrixDerivative
import ThermalCrystals.Ground.LiftPrincipalSecondTag
import ThermalCrystals.Ground.LiftTransverseSourceJet
import ThermalCrystals.Ground.LiftVaryingCoulombFlux

/-! # Testing the signed differentiated Coulomb drift on nested physical rows -/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

abbrev yAxis (i : Fin 3) := EuclideanSpace.single i (1:ℝ)
def yTestDerivative (i : Fin 3) (φ : Phys → ℝ) (y : Phys) := fderiv ℝ φ y (yAxis i)

theorem yTestDerivative_smooth (i : Fin 3) {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (yTestDerivative i φ) := (hs.fderiv_right (by simp)).clm_apply contDiff_const

theorem yTestDerivative_comm (i j : Fin 3) {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) :
    yTestDerivative i (yTestDerivative j φ)=yTestDerivative j (yTestDerivative i φ) := by
  funext y
  have eq (b c : Fin 3) : yTestDerivative b (yTestDerivative c φ) y=fderiv ℝ (fderiv ℝ φ) y (yAxis b) (yAxis c) := by
    unfold yTestDerivative
    rw [fderiv_clm_apply ((hs.fderiv_right (m:=∞) (by simp)).differentiable (by simp) y) (differentiableAt_const _)]
    simp
  rw [eq,eq,((hs.contDiffAt (x:=y)).isSymmSndFDerivAt (by simp)).eq (yAxis i) (yAxis j)]

theorem yTestDerivative_reorder (k i j : Fin 3) {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) :
    yTestDerivative k (yTestDerivative i (yTestDerivative j φ))=yTestDerivative i (yTestDerivative j (yTestDerivative k φ)) := by
  rw [yTestDerivative_comm k i (yTestDerivative_smooth j hs),yTestDerivative_comm k j hs]

/-- The distributional evaluation of a Hilbert-valued row on a scalar test. -/
def yProbe (φ : Phys → ℝ) (v : Phys → H) : H := ∫ y, φ y • v y

omit [CompleteSpace H] in
theorem yProbe_first {v : Phys → H} {dv : Fin 3 → Phys → H} (weak : HasHilbertWeakGradientN v dv)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 3) :
    yProbe (yTestDerivative i φ) v = -yProbe φ (dv i) := by
  simpa [yProbe,yTestDerivative,yAxis,ite_smul] using weak φ hs hc (yAxis i)

omit [CompleteSpace H] in
theorem yProbe_second {v : Phys → H} {dv : Fin 3 → Phys → H} {ddv : Fin 3 → Fin 3 → Phys → H}
    (weak : HasHilbertWeakGradientN v dv) (dweak : ∀ i, HasHilbertWeakGradientN (dv i) (ddv i))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i j : Fin 3) :
    yProbe (yTestDerivative i (yTestDerivative j φ)) v=yProbe φ (ddv i j) := by
  rw [yProbe_first weak _ (yTestDerivative_smooth j hs) (hc.fderiv_apply ℝ _) i,yProbe_first (dweak i) φ hs hc j,neg_neg]

end ThermalCrystals.Ground.LiftRegularity
