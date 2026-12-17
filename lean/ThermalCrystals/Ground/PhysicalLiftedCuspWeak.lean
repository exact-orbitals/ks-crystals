import ThermalCrystals.Ground.PhysicalLiftedCuspTrace

/-! # The weak kinetic trace after conjugation on a punctured compact test -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private axis part part_smooth testable from ThermalCrystals.Ground.PhysicalLiftedCuspKinetic
open private multiplierRow from ThermalCrystals.Ground.PhysicalLiftedCuspTrace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The sum of first-derivative commutators for a smooth test multiplier. -/
private theorem summed (u : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) (φ s : Space n → ℝ) (hs : ContDiff ℝ ∞ s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∑ i, ∫ x, part i φ x • (part i s x • u x+s x • g i x))=
      (∑ i, ∫ x, part i (s*φ) x • g i x) -
        (2:ℝ) • (∫ x, φ x • ∑ i, part i s x • g i x) -
        (∫ x, (φ x*(∑ i, part i (part i s) x)) • u x) := by
  have eq (i : Fin n) := smooth_multiplier_kinetic_test u g weak φ s hs hφ hc i
  have m (i : Fin n) : Integrable (fun x => (φ x*part i s x) • g i x) :=
    testable (hφ.continuous.mul (part_smooth i hs).continuous) hc.mul_right (g i)
  have dm (i : Fin n) : Integrable (fun x => (φ x*part i (part i s) x) • u x) :=
    testable (hφ.continuous.mul (part_smooth i (part_smooth i hs)).continuous) hc.mul_right u
  have first : (∫ x, φ x • ∑ i, part i s x • g i x) = ∑ i, ∫ x, (φ x*part i s x) • g i x := by
    simp only [Finset.smul_sum,smul_smul]
    exact integral_finsetSum _ (fun i _ => m i)
  have second : (∫ x, (φ x*∑ i, part i (part i s) x) • u x) =
      ∑ i, ∫ x, (φ x*part i (part i s) x) • u x := by
    simp only [Finset.mul_sum,Finset.sum_smul]
    exact integral_finsetSum _ (fun i _ => dm i)
  rw [first,second,Finset.smul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => eq i)

/-- Conjugating the kinetic trace on a compact test away from the nucleus
needs only an H¹ solution. Both lower-order terms use the actual gauge and its
distributional trace, with the factor (n - 1) in the inverse-radius term. -/
theorem cusp_kinetic_punctured (u : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) (κ : ℝ) (φ : Space n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (away : (0 : Space n)∉tsupport φ) :
    ∃ s : Space n → ℝ, ContDiff ℝ ∞ s ∧ (∀ x∈tsupport φ, s x=cuspGauge κ x) ∧
      (∑ i, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) •
        ((κ*cuspDirection i x) • (cuspGauge κ x • u x)+cuspGauge κ x • g i x))=
      (∑ i, ∫ x, fderiv ℝ (s*φ) x (EuclideanSpace.single i 1) • g i x) -
        (2:ℝ) • (∫ x, φ x • ∑ i, ((κ*cuspDirection i x)*cuspGauge κ x) • g i x) -
        (∫ x, (φ x*((κ^2+κ*((n:ℝ)-1)/‖x‖)*cuspGauge κ x)) • u x) := by
  obtain ⟨s,ss,read⟩ := cusp_test_multiplier κ away
  refine ⟨s,ss,fun x hx => (read x hx).1,?_⟩
  have left (i : Fin n) : (∫ x, part i φ x •
      ((κ*cuspDirection i x) • (cuspGauge κ x • u x)+cuspGauge κ x • g i x))=
      ∫ x, part i φ x • (part i s x • u x+s x • g i x) := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : x∈tsupport φ
    · have j : part i s x=(κ*cuspDirection i x)*cuspGauge κ x := (read x h).2.1 i
      simp only [j,(read x h).1,smul_smul]
    · have z : part i φ x=0 := by
        change fderiv ℝ φ x (axis i)=0
        rw [(notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
        simp
      simp only [z,zero_smul]
  have drift : (∫ x, φ x • ∑ i, part i s x • g i x) =
      ∫ x, φ x • ∑ i, ((κ*cuspDirection i x)*cuspGauge κ x) • g i x := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : x∈tsupport φ
    · have row (i : Fin n) : part i s x=(κ*cuspDirection i x)*cuspGauge κ x := (read x h).2.1 i
      simp only [row]
    · simp only [image_eq_zero_of_notMem_tsupport h,zero_smul]
  have pot : (∫ x, (φ x*∑ i, part i (part i s) x) • u x)=
      ∫ x, (φ x*((κ^2+κ*((n:ℝ)-1)/‖x‖)*cuspGauge κ x)) • u x := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : x∈tsupport φ
    · have tr : ∑ i, part i (part i s) x=(κ^2+κ*((n:ℝ)-1)/‖x‖)*cuspGauge κ x := (read x h).2.2
      simp only [tr]
    · simp only [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_smul]
  have sumlaw := summed u g weak φ s ss hφ hc
  rw [drift,pot] at sumlaw
  exact (Finset.sum_congr rfl (fun i _ => left i)).trans sumlaw

end ThermalCrystals.Ground.LiftRegularity
