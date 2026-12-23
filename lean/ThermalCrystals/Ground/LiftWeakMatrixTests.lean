module

public import ThermalCrystals.Ground.LiftSecondTagForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Hilbert-valued tests for differentiating a varying form -/

@[expose] public noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A test with continuous coordinate derivatives obeys the Bochner weak
gradient identity. Only coordinate line derivatives enter this proof. -/
theorem weak_of_coordinate_lines {v : Euclid n → H} {g : Fin n → Euclid n → H}
    (hv : Continuous v) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i x, HasLineDerivAt ℝ v (g i x) x (EuclideanSpace.single i (1:ℝ))) :
    HasHilbertWeakGradientN v g := by
  intro φ hs hc d
  let e (i : Fin n) := EuclideanSpace.single i (1:ℝ)
  let p (i : Fin n) (x : Euclid n) := fderiv ℝ φ x (e i)
  have cp (i : Fin n) : Continuous (p i) := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp (i : Fin n) : HasCompactSupport (p i) := hc.fderiv_apply ℝ (e i)
  have h1 (i : Fin n) : Integrable (fun x => p i x • v x) :=
    ((cp i).smul hv).integrable_of_hasCompactSupport (hp i).smul_right
  have h2 (i : Fin n) : Integrable (fun x => φ x • g i x) :=
    (hs.continuous.smul (hg i)).integrable_of_hasCompactSupport hc.smul_right
  have ider (i : Fin n) : (∫ x, p i x • v x) = -(∫ x, φ x • g i x) := by
    have eq := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)) (h1 i) (h2 i)
      ((hs.continuous.smul hv).integrable_of_hasCompactSupport hc.smul_right)
      (fun x _ => ((hs.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (e i))) (fun x _ => hd i x)
    simpa using (congrArg Neg.neg eq).symm
  have lhs (x : Euclid n) : fderiv ℝ φ x d • v x = ∑ i, d i • (p i x • v x) := by
    rw [fderiv_eq_sum_axes,Finset.sum_smul]
    simp only [mul_smul,p,e]
  have rhs (x : Euclid n) : φ x • ∑ i, d i • g i x = ∑ i, d i • (φ x • g i x) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  simp only [lhs,rhs]
  have l (i : Fin n) : Integrable (fun x => d i • (p i x • v x)) := (h1 i).smul (d i)
  have r (i : Fin n) : Integrable (fun x => d i • (φ x • g i x)) := (h2 i).smul (d i)
  rw [integral_finsetSum _ (fun i _ => l i),integral_finsetSum _ (fun i _ => r i)]
  simp only [integral_smul,ider,smul_neg,Finset.sum_neg_distrib]

end ThermalCrystals.Ground.LiftRegularity
