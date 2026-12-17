import ThermalCrystals.Ground.LiftDifferentiatedEquation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Physical first derivatives determine all mixed energy rows -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

/-- Injectivity of the physical inclusion lifts the weak derivative to the form fiber.
No inverse bound on the inclusion is required. -/
theorem weakGradient_of_injective_fiber (I : F →L[ℝ] H) (hinj : Function.Injective I)
    (u : Column n F) (g : Fin n → Column n F)
    (h : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun j => I.compLpL 2 volume (g j))) :
    HasHilbertWeakGradientN u (fun j => g j) := by
  apply (weakGradient_iff_tests _ _).mpr
  intro φ hd hc v
  apply hinj
  have eq := (weakGradient_iff_tests _ _).mp h φ hd hc v
  simpa only [scalarTest,derivativeTest,probe_fiber,map_zero,map_sum,map_add,map_smul] using eq

private theorem weak_axis (f : Column n H) (g : Fin n → Column n H)
    (h : HasHilbertWeakGradientN f (fun j => g j)) (φ : Space n → ℝ)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin n) :
    (∫ x, φ x • g i x) = -(∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) := by
  have hi := h φ hd hc (EuclideanSpace.single i 1)
  simpa [ite_smul] using congrArg Neg.neg hi.symm

/-- Mixed weak Hessian entries commute on arbitrary real Hilbert-valued L² columns. -/
theorem weak_hessian_symmetric (u : Column n H) (g : Fin n → Column n H)
    (hess : Fin n → Fin n → Column n H) (hu : HasHilbertWeakGradientN u (fun j => g j))
    (hg : ∀ i, HasHilbertWeakGradientN (g i) (fun j => hess i j)) (i j : Fin n) :
    hess i j = hess j i := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro φ hd hc
  let axis (a : Fin n) := EuclideanSpace.single a (1:ℝ)
  let D (a : Fin n) (x : Space n) := fderiv ℝ φ x (axis a)
  have hD (a : Fin n) : ContDiff ℝ ∞ (D a) :=
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcD (a : Fin n) : HasCompactSupport (D a) := hc.fderiv_apply ℝ _
  have second (a b : Fin n) (x : Space n) :
      fderiv ℝ (D a) x (axis b) = fderiv ℝ (fderiv ℝ φ) x (axis b) (axis a) := by
    dsimp only [D]
    rw [fderiv_clm_apply ((hd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      (differentiableAt_const _)]
    simp
  rw [weak_axis _ _ (hg i) φ hd hc j, weak_axis _ _ (hg j) φ hd hc i]
  change -(∫ x, D j x • g i x) = -(∫ x, D i x • g j x)
  rw [weak_axis _ _ hu (D j) (hD j) (hcD j) i, weak_axis _ _ hu (D i) (hD i) (hcD i) j]
  simp only [neg_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change fderiv ℝ (D j) x (axis i) • u x = fderiv ℝ (D i) x (axis j) • u x
    rw [second,second,((hd.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (axis i) (axis j)]

/-- A mixed graph vector for each physical first derivative already supplies the
weak form row and all the kinetic rows required to differentiate the equation. -/
theorem physical_derivative_rows (I : F →L[ℝ] H) (hinj : Function.Injective I)
    (w : energyGraph n I) (dw : Fin n → energyGraph n I)
    (physical : ∀ i, energyValue I (dw i) = energyGradient I i w) :
    HasHilbertWeakGradientN (energyTransverse I w) (fun i => energyTransverse I (dw i)) ∧
    ∀ a, HasHilbertWeakGradientN (energyGradient I a w) (fun i => energyGradient I a (dw i)) := by
  have base := energyValue_gradient I w
  have next (i : Fin n) : HasHilbertWeakGradientN (energyGradient I i w) (fun j => energyGradient I j (dw i)) :=
    physical i ▸ energyValue_gradient I (dw i)
  refine ⟨weakGradient_of_injective_fiber I hinj _ _ ?_,?_⟩
  · change HasHilbertWeakGradientN (energyValue I w) (fun j => energyValue I (dw j))
    simpa only [physical] using base
  · intro a
    have comm (i : Fin n) := weak_hessian_symmetric _ _ _ base next a i
    simpa only [← comm] using next a

end ThermalCrystals.Ground.LiftRegularity
