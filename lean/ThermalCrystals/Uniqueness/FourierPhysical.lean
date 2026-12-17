import ThermalCrystals.Uniqueness.CellCover
import ThermalCrystals.Smooth
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Fourier modes on the physical lift have the phase determined by the
inverse-transpose lattice momentum, with no coordinate normalization omitted. -/
theorem lift_mFourier_exp (L : Lattice) (n : Fin 3 → ℤ) (y : Phys) :
    L.lift (fun θ => UnitAddTorus.mFourier n θ) y =
      Complex.exp (∑ i : Fin 3, Complex.I * (L.momentum 0 n i : ℂ) * (y i : ℂ)) := by
  change (∏ i : Fin 3, fourier (n i) (((L.A⁻¹.mulVec (fun k => y k)) i : ℝ) : UnitAddCircle)) = _
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.zero_apply, add_zero, Fin.sum_univ_three]
  push_cast
  ring

/-- Physical Fourier modes are smooth, directly from their actual phase. -/
theorem contDiff_lift_mFourier (L : Lattice) (n : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (L.lift (fun θ => UnitAddTorus.mFourier n θ)) := by
  have he : L.lift (fun θ => UnitAddTorus.mFourier n θ) = fun y =>
      Complex.exp (∑ i : Fin 3, Complex.I * (L.momentum 0 n i : ℂ) * (y i : ℂ)) :=
    funext (lift_mFourier_exp L n)
  rw [he]
  apply ContDiff.cexp
  apply ContDiff.sum
  intro i hi
  have hi : ContDiff ℝ ∞ (fun y : Phys => y i) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Phys →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hi)

/-- The physical derivative of a Fourier mode is its actual physical momentum
component, including both the inverse lattice and the factor 2π. -/
theorem fderiv_lift_mFourier (L : Lattice) (n : Fin 3 → ℤ) (x : Phys) (j : Fin 3) :
    fderiv ℝ (L.lift (fun θ => UnitAddTorus.mFourier n θ)) x (EuclideanSpace.single j 1) =
      Complex.I * (L.momentum 0 n j : ℂ) * L.lift (fun θ => UnitAddTorus.mFourier n θ) x := by
  let ℓ : Phys →L[ℝ] ℂ := ∑ i : Fin 3,
    (Complex.I * (L.momentum 0 n i : ℂ)) •
      (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i))
  have hell (y : Phys) : ℓ y = ∑ i : Fin 3, Complex.I * (L.momentum 0 n i : ℂ) * (y i : ℂ) := by
    simp [ℓ]
  have he (y : Phys) : L.lift (fun θ => UnitAddTorus.mFourier n θ) y = Complex.exp (ℓ y) := by
    rw [lift_mFourier_exp, hell]
  have hfun : L.lift (fun θ => UnitAddTorus.mFourier n θ) = fun y => Complex.exp (ℓ y) := funext he
  rw [hfun, (ℓ.hasFDerivAt.cexp).fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [← he]
  have hℓ : ℓ (EuclideanSpace.single j 1) = Complex.I * (L.momentum 0 n j : ℂ) := by
    fin_cases j <;> simp [hell, Fin.sum_univ_three]
  rw [hℓ]
  ring

/-- The physical lift of a finite Fourier polynomial is smooth. -/
theorem contDiff_lift_fourier_sum (L : Lattice) (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ℂ) :
    ContDiff ℝ ∞ (L.lift (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ)) := by
  change ContDiff ℝ ∞ (fun x => ∑ n ∈ s, a n * L.lift (fun θ => UnitAddTorus.mFourier n θ) x)
  exact ContDiff.sum fun n _ => contDiff_const.mul (contDiff_lift_mFourier L n)

/-- Differentiating a finite physical Fourier polynomial commutes with its
finite sum; each mode retains the full physical lattice momentum. -/
theorem fderiv_lift_fourier_sum (L : Lattice) (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ℂ) (x : Phys) (j : Fin 3) :
    fderiv ℝ (L.lift (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ)) x
      (EuclideanSpace.single j 1) =
      ∑ n ∈ s, a n * (Complex.I * (L.momentum 0 n j : ℂ) *
        L.lift (fun θ => UnitAddTorus.mFourier n θ) x) := by
  change fderiv ℝ (fun x => ∑ n ∈ s, a n * L.lift (fun θ => UnitAddTorus.mFourier n θ) x) x _ = _
  have hd : ∀ n ∈ s, DifferentiableAt ℝ
      (fun y => a n * L.lift (fun θ => UnitAddTorus.mFourier n θ) y) x :=
    fun n _ => (differentiableAt_const (a n)).mul
      ((contDiff_lift_mFourier L n).differentiable (by simp) x)
  rw [fderiv_fun_sum hd]
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [fderiv_const_mul ((contDiff_lift_mFourier L n).differentiable (by simp) x), smul_apply]
  change a n * fderiv ℝ (L.lift (fun θ => UnitAddTorus.mFourier n θ)) x _ = _
  rw [fderiv_lift_mFourier]

end ThermalCrystals.Uniqueness
