module

public import ThermalCrystals.Ground.RetainedPointwiseAxis
public import ThermalCrystals.Ground.CoulombCuspRegularityTools

/-! # The Coulomb equation of the projected leading trace -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport CuspWeakLimit

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
    (P : U.RetainedChart)

theorem coordinateLaplacian_eq_laplacian (φ : Phys → ℝ) (y : Phys) :
    coordinateLaplacian φ y = Laplacian.laplacian φ y := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  unfold coordinateLaplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.basisFun_apply]
  congr 1
  ext v
  fin_cases v <;> rfl

private theorem weight_smul_integrable {ζ : ℝ} {φ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {f : Phys → ℂ} (hf : Continuous f) :
    Integrable (fun y => weight ζ φ y • f y) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hw := weight_integrable (ζ := ζ) hφ hc
  refine (hw.norm.mul_const B).mono'
    (hw.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ tsupport φ
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB y hy) (norm_nonneg _)
  · simp only [weight_zero hy,zero_smul,norm_zero,zero_mul,le_refl]

/-- The Coulomb operator at the second nucleus maps the projected trace to a function that is
continuous on the chart, in the sense of distributions. -/
theorem projectedTrace_equation (τ : TestIndex) (j : Fin 3) :
    let ζ := centreCharge M U.nucleus
    ContDiffOn ℝ 1 (fun y => Real.exp (ζ * ‖y‖) • P.projectedTrace τ j y) (ball 0 P.r) ∧
      ∃ h : Phys → ℂ, ContinuousOn h (ball 0 P.r) ∧
        ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 P.r →
          (∫ y, weight ζ φ y • P.projectedTrace τ j y) = ∫ y, φ y • h y := by
  intro ζ
  let A := Fin (2*(U.q+1)+1)
  let b := fun a : A => (harmonicGradCoeff U.q a P.component j : ℂ)
  let v := fun (a : A) (y : Phys) => Real.exp (-ζ * ‖y‖) • P.value (U.q+1) a τ (0,y)
  constructor
  · simp only [projectedTrace, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel,
      Real.exp_zero, one_smul, ζ]
    exact ContDiffOn.sum (fun a _ => contDiffOn_const.mul (P.trace_contDiff a τ))
  choose h ch eq using fun a : A => P.trace_equation a τ
  refine ⟨fun y => ∑ a, b a * h a y,
    continuousOn_finsetSum _ fun a _ => continuousOn_const.mul (ch a), ?_⟩
  intro φ hφ hc hs
  have ce : Continuous (fun y : Phys => Real.exp (-ζ * ‖y‖)) := by fun_prop
  have cv (a : A) : Continuous (v a) :=
    ce.smul
      ((P.value_continuous (U.q+1) (by omega) a τ).comp (continuous_const.prodMk continuous_id))
  have ih (a : A) : Integrable (fun y => φ y • h a y) := by
    rw [← integrableOn_univ]
    have hK : IntegrableOn (fun y => φ y • h a y) (tsupport φ) :=
      (hφ.continuous.continuousOn.smul ((ch a).mono hs)).integrableOn_compact hc
    refine hK.of_forall_sdiff_eq_zero MeasurableSet.univ fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy.2, zero_smul]
  have test (a : A) : (∫ y, weight ζ φ y • v a y) = ∫ y, φ y • h a y := by
    simpa only [coordinateLaplacian_eq_laplacian,weight,v,ζ] using eq a φ hφ hc hs
  have left (y : Phys) : weight ζ φ y • P.projectedTrace τ j y =
      ∑ a, b a * (weight ζ φ y • v a y) := by
    simp only [projectedTrace, b, v, ζ, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have right (y : Phys) : φ y • (∑ a, b a * h a y) = ∑ a, b a * (φ y • h a y) := by
    simp only [Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [left,right]
  rw [integral_finsetSum _ (fun a _ =>
        (weight_smul_integrable (ζ := ζ) hφ hc (cv a)).const_mul (b a)),
      integral_finsetSum _ (fun a _ => (ih a).const_mul (b a))]
  simp_rw [integral_const_mul, test]

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
