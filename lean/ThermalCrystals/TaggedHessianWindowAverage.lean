module

public import ThermalCrystals.TaggedHessianCost
public import ThermalCrystals.NeutralField
public import ThermalCrystals.ElectronCount
public import ThermalCrystals.L2Norm

/-! # The average of a localized Hessian over the centres -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Interacting.TaggedHessian
/-- The average of a localized integral over all centres is the integral of the localizing
function times the full integral. -/
theorem window_average {X : Type*} [MeasurableSpace X] (P : Measure X) [SFinite P]
    (S : Lattice) (pos : X → Cell) (hp : Measurable pos) (W : Cell → ℝ) (mW : Measurable W)
    {C : ℝ} (bd : ∀ x, ‖W x‖ ≤ C) (u : X → ℝ) (hu : Integrable u P) :
    (∫ z, ∫ q,W (z-pos q)*u q ∂P ∂cellMeasure S) =
      (∫ z,W z ∂cellMeasure S)*(∫ q,u q ∂P) := by
  let ν := cellMeasure S
  let F (p : Cell × X) := W (p.1-pos p.2)*u p.2
  have m : Measurable (fun p : Cell × X => W (p.1-pos p.2)) := mW.comp (measurable_fst.sub (hp.comp measurable_snd))
  have hg : Integrable F (ν.prod P) := (hu.comp_snd (μ:=ν)).bdd_mul m.aestronglyMeasurable
    (c:=C) (.of_forall fun p => bd _)
  have unit (q : X) : (∫ z,W (z-pos q) ∂ν) = ∫ z,W z ∂ν := by
    simp only [ν,cellMeasure,integral_smul_measure,integral_sub_right_eq_self]
  change (∫ z, ∫ q,F (z,q) ∂P ∂ν)=_
  rw [←integral_prod F hg,integral_prod_symm F hg]
  calc
    _ = ∫ q, (∫ z,W z ∂ν)*u q ∂P := integral_congr_ae (.of_forall fun q => by dsimp only [F]; rw [integral_mul_const,unit])
    _ = _ := integral_const_mul ..

/-- The average over all centres of the localized tagged Hessian of finitely many functions is the
integral of the localizing function times the full tagged Hessian. -/
theorem finite_column_window_average (S : Lattice) {N : ℕ} (J : Finset ℕ) (p : ℕ → ℝ)
    (u : ℕ → SpaceSpinL2 S N) (W : Cell → ℝ) (mW : Measurable W) {C : ℝ} (bd : ∀ x,‖W x‖≤C) :
    ∑ t∈J,p t * ∑ i,∑ a, (∫ z, ∫ q, W (z-(q i).1)*‖WeightedDerivatives.second S (u t) i a q‖^2
      ∂fermionConfigMeasure S N ∂cellMeasure S) =
      (∫ z, W z ∂cellMeasure S)*(∑ t∈J,p t * ∑ i,∑ a,‖WeightedDerivatives.second S (u t) i a‖^2) := by
  have eqn (t i a) := window_average (fermionConfigMeasure S N) S
    (fun q => (q i).1) (measurable_fst.comp (measurable_pi_apply i)) W mW bd
    (fun q => ‖WeightedDerivatives.second S (u t) i a q‖^2) (Lp.memLp _).norm.integrable_sq
  simp_rw [eqn,integral_norm_sq_Lp,←Finset.mul_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ThermalCrystals.Interacting.TaggedHessian
