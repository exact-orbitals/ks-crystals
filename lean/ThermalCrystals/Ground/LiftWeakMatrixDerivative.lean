import ThermalCrystals.Ground.LiftWeakMatrixTests
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Local weak Leibniz rule for actual spectator form matrices -/

noncomputable section
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem pairing_integrable (v : Column n F) {θ : Space n → F} (hθ : MemLp θ 2 volume) :
    Integrable (fun x => inner ℝ (v x) (θ x)) volume := by
  apply (L2.integrable_inner (𝕜:=ℝ) v (hθ.toLp θ)).congr
  exact hθ.coeFn_toLp.mono (fun x hx => congrArg (inner ℝ (v x)) hx)

private theorem vector_test (u : Column n F) (du : Fin n → Column n F)
    (weak : HasHilbertWeakGradientN u (fun j => du j)) {θ : Space n → F} {g : Fin n → Space n → F}
    (hθ : MemLp θ 2 volume) (hg : ∀ i, MemLp (g i) 2 volume) (test : HasHilbertWeakGradientN θ g) (i : Fin n) :
    (∫ x, inner ℝ (du i x) (θ x)) = -(∫ x, inner ℝ (u x) (g i x)) := by
  let v := hθ.toLp θ
  let dv := fun i => (hg i).toLp (g i)
  have w : HasHilbertWeakGradientN v (fun i => dv i) :=
    weakGradient_congr_ae test hθ.coeFn_toLp.symm (fun i => (hg i).coeFn_toLp.symm)
  have h := weak_rows_pair u v du dv weak w i
  simp only [L2.inner_def] at h
  have left := integral_congr_ae (hθ.coeFn_toLp.mono (fun x hx => congrArg (inner ℝ (du i x)) hx))
  have right := integral_congr_ae ((hg i).coeFn_toLp.mono (fun x hx => congrArg (inner ℝ (u x)) hx))
  exact left.symm.trans (h.trans (congrArg Neg.neg right))

private theorem matrix_test_rows (U : Set (Space n)) (B : Space n → F →L[ℝ] F) (D : Fin n → Space n → F →L[ℝ] F)
    (cb : Continuous B) (cd : ∀ j, Continuous (D j))
    (der : ∀ j y, y∈U → HasLineDerivAt ℝ B (D j y) y (EuclideanSpace.single j (1:ℝ)))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆U) (z : F) :
    let e := fun j : Fin n => EuclideanSpace.single j (1:ℝ)
    let v := fun y => φ y • B y z
    let grad := fun j y => fderiv ℝ φ y (e j) • B y z + φ y • D j y z
    MemLp v 2 volume ∧ (∀ j, MemLp (grad j) 2 volume) ∧ HasHilbertWeakGradientN v grad := by
  intro e v grad
  let p := fun j y => fderiv ℝ φ y (e j)
  have cp (j : Fin n) : Continuous (p j) := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have cv : Continuous v := hs.continuous.smul (cb.clm_apply continuous_const)
  have cg (j : Fin n) : Continuous (grad j) :=
    ((cp j).smul (cb.clm_apply continuous_const)).add (hs.continuous.smul ((cd j).clm_apply continuous_const))
  refine ⟨cv.memLp_of_hasCompactSupport hc.smul_right,fun j => (cg j).memLp_of_hasCompactSupport
    ((hc.fderiv_apply ℝ (e j)).smul_right.add hc.smul_right),weak_of_coordinate_lines cv cg (fun i y => ?_)⟩
  by_cases hy : y∈tsupport φ
  · have hf := (hs.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt (e i)
    have hB := der i y (inside hy)
    have hZ := hB.clm_apply (hasDerivAt_const (x:=(0:ℝ)) z)
    change HasDerivAt (fun t : ℝ => φ (y+t•e i)) (fderiv ℝ φ y (e i)) 0 at hf
    have g := hf.smul hZ
    change HasDerivAt (fun t : ℝ => φ (y+t•e i) • B (y+t•e i) z) _ 0
    change HasDerivAt (fun t : ℝ => φ (y+t•e i) • B (y+t•e i) z)
      _ 0 at g
    simpa [grad,add_comm] using g
  · have ev : v =ᶠ[𝓝 y] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hy).mono (fun t ht => by change φ t • _ = _; simp [show φ t=0 from ht])
    have zero : grad i y=0 := by simp [grad,fderiv_of_notMem_tsupport ℝ hy,image_eq_zero_of_notMem_tsupport hy]
    rw [zero]
    exact ev.hasLineDerivAt_iff.mpr (hasDerivAt_const (x:=(0:ℝ)) (0:F))

/-- The local product rule differentiates the true matrix acting on a weak
physical row. Smooth tests may contain the second nucleus. -/
theorem weak_matrix_derivative (U : Set (Space n)) (B : Space n → F →L[ℝ] F) (D : Fin n → Space n → F →L[ℝ] F)
    (cb : Continuous B) (cd : ∀ i, Continuous (D i))
    (sym : ∀ y, (B y).toLinearMap.IsSymmetric) (dsym : ∀ i y, (D i y).toLinearMap.IsSymmetric)
    (der : ∀ i y, y∈U → HasLineDerivAt ℝ B (D i y) y (EuclideanSpace.single i (1:ℝ)))
    (u : Column n F) (du : Fin n → Column n F) (weak : HasHilbertWeakGradientN u (fun j => du j))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆U) (z : F) (i : Fin n) :
    (∫ y, fderiv ℝ φ y (EuclideanSpace.single i (1:ℝ))*inner ℝ (B y (u y)) z) =
      -((∫ y, φ y*inner ℝ (D i y (u y)) z)+(∫ y, φ y*inner ℝ (B y (du i y)) z)) := by
  let p := fun y => fderiv ℝ φ y (EuclideanSpace.single i (1:ℝ))
  have test := matrix_test_rows U B D cb cd der φ hs hc inside z
  have eq := vector_test u du weak test.1 test.2.1 test.2.2 i
  have h₁ := pairing_integrable u (θ:=fun y => p y • B y z)
    ((((hs.continuous_fderiv (by simp)).clm_apply continuous_const).smul (cb.clm_apply continuous_const)).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _).smul_right)
  have h₂ := pairing_integrable u (θ:=fun y => φ y • D i y z)
    ((hs.continuous.smul ((cd i).clm_apply continuous_const)).memLp_of_hasCompactSupport hc.smul_right)
  simp only [inner_add_right] at eq
  rw [integral_add h₁ h₂] at eq
  have bb (y : Space n) (v θ : F) : inner ℝ v (B y θ)=inner ℝ (B y v) θ := (sym y v θ).symm
  have dd (y : Space n) (v θ : F) : inner ℝ v (D i y θ)=inner ℝ (D i y v) θ := (dsym i y v θ).symm
  simp only [real_inner_smul_right,bb,dd,p] at eq
  linarith only [eq]

end ThermalCrystals.Ground.LiftRegularity
