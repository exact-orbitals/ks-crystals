import ThermalCrystals.Ground.TangentHarmonicInterface
import ThermalCrystals.Ground.AngularHardy

/-!
# Real and complex solid-harmonic expansions
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground.TangentPhysical

open MvPolynomial

/-- Real part of a complex polynomial, coefficient by coefficient. -/
def rePoly (p : MvPolynomial (Fin 3) ℂ) : Poly3 :=
  ∑ d ∈ p.support, monomial d (p.coeff d).re

/-- Imaginary part of a complex polynomial, coefficient by coefficient. -/
def imPoly (p : MvPolynomial (Fin 3) ℂ) : Poly3 :=
  ∑ d ∈ p.support, monomial d (p.coeff d).im

@[simp] theorem coeff_rePoly (p : MvPolynomial (Fin 3) ℂ) (d : Fin 3 →₀ ℕ) :
    (rePoly p).coeff d = (p.coeff d).re := by
  classical
  by_cases hd : d ∈ p.support
  · simp [rePoly, coeff_monomial, hd]
  · have hz : p.coeff d = 0 := by simpa using hd
    simp [rePoly, coeff_monomial, hd, hz]

@[simp] theorem coeff_imPoly (p : MvPolynomial (Fin 3) ℂ) (d : Fin 3 →₀ ℕ) :
    (imPoly p).coeff d = (p.coeff d).im := by
  classical
  by_cases hd : d ∈ p.support
  · simp [imPoly, coeff_monomial, hd]
  · have hz : p.coeff d = 0 := by simpa using hd
    simp [imPoly, coeff_monomial, hd, hz]

theorem eval_rePoly (p : MvPolynomial (Fin 3) ℂ) (x : Phys) :
    peval (rePoly p) x = (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p).re := by
  classical
  have hprod (d : Fin 3 →₀ ℕ) :
      (∏ i, ((x i : ℝ) : ℂ) ^ d i) = ((∏ i, x i ^ d i : ℝ) : ℂ) := by
    push_cast
    rfl
  have hprodre (d : Fin 3 →₀ ℕ) :
      (∏ i, ((x i : ℝ) : ℂ) ^ d i).re = ∏ i, x i ^ d i := by
    calc
      _ = ((∏ i, x i ^ d i : ℝ) : ℂ).re := congrArg Complex.re (hprod d)
      _ = _ := Complex.ofReal_re _
  have hprodim (d : Fin 3 →₀ ℕ) :
      (∏ i, ((x i : ℝ) : ℂ) ^ d i).im = 0 := by
    calc
      _ = ((∏ i, x i ^ d i : ℝ) : ℂ).im := congrArg Complex.im (hprod d)
      _ = _ := Complex.ofReal_im _
  calc
    peval (rePoly p) x = ∑ d ∈ p.support, (p.coeff d).re * ∏ i, x i ^ d i := by
      simp only [peval, rePoly, map_sum, eval_monomial]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hz : (p.coeff d).re = 0 <;> simp [hz]
    _ = _ := by
      rw [MvPolynomial.eval_eq']
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Complex.mul_re, hprodre d, hprodim d]
      ring

theorem eval_imPoly (p : MvPolynomial (Fin 3) ℂ) (x : Phys) :
    peval (imPoly p) x = (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p).im := by
  classical
  have hprod (d : Fin 3 →₀ ℕ) :
      (∏ i, ((x i : ℝ) : ℂ) ^ d i) = ((∏ i, x i ^ d i : ℝ) : ℂ) := by
    push_cast
    rfl
  have hprodre (d : Fin 3 →₀ ℕ) :
      (∏ i, ((x i : ℝ) : ℂ) ^ d i).re = ∏ i, x i ^ d i := by
    calc
      _ = ((∏ i, x i ^ d i : ℝ) : ℂ).re := congrArg Complex.re (hprod d)
      _ = _ := Complex.ofReal_re _
  have hprodim (d : Fin 3 →₀ ℕ) :
      (∏ i, ((x i : ℝ) : ℂ) ^ d i).im = 0 := by
    calc
      _ = ((∏ i, x i ^ d i : ℝ) : ℂ).im := congrArg Complex.im (hprod d)
      _ = _ := Complex.ofReal_im _
  calc
    peval (imPoly p) x = ∑ d ∈ p.support, (p.coeff d).im * ∏ i, x i ^ d i := by
      simp only [peval, imPoly, map_sum, eval_monomial]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hz : (p.coeff d).im = 0 <;> simp [hz]
    _ = _ := by
      rw [MvPolynomial.eval_eq']
      simp only [Complex.im_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Complex.mul_im, hprodre d, hprodim d]
      ring

theorem isHomogeneous_rePoly {m : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p.IsHomogeneous m) : (rePoly p).IsHomogeneous m := by
  intro d hd
  apply hp
  intro hzero
  apply hd
  simp [hzero]

theorem isHomogeneous_imPoly {m : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p.IsHomogeneous m) : (imPoly p).IsHomogeneous m := by
  intro d hd
  apply hp
  intro hzero
  apply hd
  simp [hzero]

/-- The analytic Laplacian of a real coordinate polynomial is its algebraic Laplacian. -/
theorem laplacian_peval (q : Poly3) (x : Phys) :
    (Δ (peval q)) x = peval (polyLap q) x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (peval q) e]
  simp only [polyLap_apply, peval_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he (v : Phys) : fderiv ℝ (peval q) v (e i) = peval (pderiv i q) v := by
    simpa [e] using fderiv_peval_single q v i
  have hfun : (fun v => fderiv ℝ (peval q) v (e i)) = peval (pderiv i q) := funext he
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (peval q)) x :=
    ((contDiff_peval q).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable_one x
  have heval : fderiv ℝ (fun v => fderiv ℝ (peval q) v (e i)) x (e i) =
      fderiv ℝ (fderiv ℝ (peval q)) x (e i) (e i) := by
    rw [fderiv_clm_apply hdf (differentiableAt_const (e i))]
    simp
  rw [← heval, hfun]
  simpa [e] using fderiv_peval_single (pderiv i q) x i

theorem polyLap_rePoly_eq_zero {p : MvPolynomial (Fin 3) ℂ}
    (hp : HarmonicOnNhd (fun x : Phys => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p)
      Set.univ) :
    polyLap (rePoly p) = 0 := by
  have hr := hp.comp_CLM Complex.reCLM
  have hr' : HarmonicOnNhd (peval (rePoly p)) Set.univ := by
    simpa only [Function.comp_def, Complex.reCLM_apply, ← eval_rePoly] using hr
  have hall (x : Phys) : peval (polyLap (rePoly p)) x = 0 := by
    have h := (hr' x (Set.mem_univ x)).2.self_of_nhds
    rwa [laplacian_peval] at h
  apply MvPolynomial.funext
  intro x
  simpa [peval] using hall (WithLp.toLp 2 x)

theorem polyLap_imPoly_eq_zero {p : MvPolynomial (Fin 3) ℂ}
    (hp : HarmonicOnNhd (fun x : Phys => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p)
      Set.univ) :
    polyLap (imPoly p) = 0 := by
  have hi := hp.comp_CLM Complex.imCLM
  have hi' : HarmonicOnNhd (peval (imPoly p)) Set.univ := by
    simpa only [Function.comp_def, Complex.imCLM_apply, ← eval_imPoly] using hi
  have hall (x : Phys) : peval (polyLap (imPoly p)) x = 0 := by
    have h := (hi' x (Set.mem_univ x)).2.self_of_nhds
    rwa [laplacian_peval] at h
  apply MvPolynomial.funext
  intro x
  simpa [peval] using hall (WithLp.toLp 2 x)

/-- Coordinates of a real solid harmonic in the canonical basis. -/
def solidCoeff {m : ℕ} {q : Poly3} (hq : q ∈ harmSpace m) (a : Fin (2 * m + 1)) : ℝ :=
  (harmBasis m).repr ⟨sphL2 q, Submodule.mem_map_of_mem hq⟩ a

/-- A real solid harmonic is the finite combination of the canonical basis vectors. -/
theorem eq_sum_sphHarmPoly {m : ℕ} {q : Poly3} (hq : q ∈ harmSpace m) :
    q = ∑ a, solidCoeff hq a • sphHarmPoly m a := by
  rw [← sub_eq_zero]
  have hmem : q - ∑ a, solidCoeff hq a • sphHarmPoly m a ∈ harmSpace m :=
    Submodule.sub_mem _ hq (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (sphHarmPoly_mem m a))
  apply eq_zero_of_sphL2_eq_zero (mem_harmSpace.1 hmem).1
  have h := congrArg Subtype.val ((harmBasis m).sum_repr
    (⟨sphL2 q, Submodule.mem_map_of_mem hq⟩ : harmL2 m))
  rw [map_sub, map_sum]
  simp only [map_smul, sphL2_sphHarmPoly, solidCoeff]
  have h' : sphL2 q = ∑ a, solidCoeff hq a • sphHarmLp m a := by
    simpa [solidCoeff, sphHarmLp] using h.symm
  exact sub_eq_zero.2 h'

/-- Coefficients of a complex solid harmonic in the canonical real basis. -/
def complexSphCoeff {m : ℕ} (p : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous m)
    (hh : HarmonicOnNhd (fun x : Phys => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p) Set.univ)
    (a : Fin (2 * m + 1)) : ℂ :=
  (solidCoeff (mem_harmSpace.2 ⟨isHomogeneous_rePoly hp, polyLap_rePoly_eq_zero hh⟩) a : ℂ) +
    Complex.I * (solidCoeff (mem_harmSpace.2 ⟨isHomogeneous_imPoly hp, polyLap_imPoly_eq_zero hh⟩) a : ℂ)

theorem eval_eq_sum_complexSphCoeff {m : ℕ} (p : MvPolynomial (Fin 3) ℂ)
    (hp : p.IsHomogeneous m)
    (hh : HarmonicOnNhd (fun x : Phys => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p) Set.univ)
    (x : Phys) :
    MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p =
      ∑ a, complexSphCoeff p hp hh a * (sphHarm m a x : ℂ) := by
  let hqr : rePoly p ∈ harmSpace m :=
    mem_harmSpace.2 ⟨isHomogeneous_rePoly hp, polyLap_rePoly_eq_zero hh⟩
  let hqi : imPoly p ∈ harmSpace m :=
    mem_harmSpace.2 ⟨isHomogeneous_imPoly hp, polyLap_imPoly_eq_zero hh⟩
  have hr := congrArg (fun q : Poly3 => peval q x) (eq_sum_sphHarmPoly hqr)
  have hi := congrArg (fun q : Poly3 => peval q x) (eq_sum_sphHarmPoly hqi)
  simp only [peval_sum, peval_smul_poly] at hr hi
  calc
    MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p =
        ((MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p).re : ℂ) +
          Complex.I * ((MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p).im : ℂ) :=
      by simpa [mul_comm] using (Complex.re_add_im
        (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p)).symm
    _ = (peval (rePoly p) x : ℂ) + Complex.I * (peval (imPoly p) x : ℂ) := by
      rw [eval_rePoly, eval_imPoly]
    _ = ∑ a, complexSphCoeff p hp hh a * (sphHarm m a x : ℂ) := by
      rw [hr, hi]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [complexSphCoeff, sphHarm]
      ring

end ThermalCrystals.Ground.TangentPhysical
