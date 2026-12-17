import ThermalCrystals.Ground.PhysicalLiftedCuspWeak

/-! # Exact cancellation of the lifted x Coulomb charge in the weak kinetic form -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private axis part testable from ThermalCrystals.Ground.PhysicalLiftedCuspKinetic
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem local_weight {φ b : Space n → ℝ} (s : Continuous φ) (c : HasCompactSupport φ)
    (away : (0:Space n)∉tsupport φ) (cb : ∀ x≠0, ContinuousAt b x) (u : Column n H) :
    Integrable (fun x => (φ x*b x) • u x) := by
  have cont : Continuous (φ*b) := continuous_iff_continuousAt.mpr (fun x => by
    by_cases hx : x=0
    · subst x
      apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp away).mono (fun t h => by simp [h])
    · exact s.continuousAt.mul (cb x hx))
  exact testable cont c.mul_right u

private theorem angular_sum (κ : ℝ) (u : Space n → H) (g : Fin n → Space n → H) {x : Space n} (hx : x≠0) :
    ∑ i, (κ*cuspDirection i x) • ((κ*cuspDirection i x) • (cuspGauge κ x • u x)+cuspGauge κ x • g i x) =
      (∑ i, ((κ*cuspDirection i x)*cuspGauge κ x) • g i x)+κ^2 • (cuspGauge κ x • u x) := by
  let v := cuspGauge κ x • u x
  change (∑ i, (κ*cuspDirection i x) • ((κ*cuspDirection i x) • v+cuspGauge κ x • g i x)) = _+κ^2 • v
  have fix : ∑ i, (κ*cuspDirection i x)*(κ*cuspDirection i x)=κ^2 := by
    simp only [←sq,mul_pow,←Finset.mul_sum,cuspDirection_sq_sum hx,mul_one]
  simp only [smul_add,smul_smul,Finset.sum_add_distrib,←Finset.sum_smul,fix,add_comm]

/-- The weak kinetic form plus the true drift and shift of the gauged mode
equals the original form with the bare attractive pole, at every degree.
No second derivative of the physical solution is assumed. -/
theorem lifted_coulomb_weak_cancellation (d : ℕ) (Z : ℝ) (u : Column (2*d+3) H)
    (g : Fin (2*d+3) → Column (2*d+3) H) (weak : HasHilbertWeakGradientN u (fun i => g i))
    (φ : Space (2*d+3) → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (away : (0 : Space (2*d+3))∉tsupport φ) :
    let κ := Z/((d:ℝ)+1)
    let v := fun x => cuspGauge κ x • u x
    let b := fun i x => (κ*cuspDirection i x) • v x + cuspGauge κ x • g i x
    ∃ s : Space (2*d+3) → ℝ, ContDiff ℝ ∞ s ∧ (∀ x∈tsupport φ, s x=cuspGauge κ x) ∧
      (1/2:ℝ) • (∑ i, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • b i x) +
        (∫ x, φ x • ∑ i, (κ*cuspDirection i x) • b i x) - (κ^2/2) • (∫ x, φ x • v x) =
      (1/2:ℝ) • (∑ i, ∫ x, fderiv ℝ (s*φ) x (EuclideanSpace.single i 1) • g i x) -
        (∫ x, φ x • ((Z/‖x‖) • v x)) := by
  intro κ v b
  let h := cuspGauge (n:=2*d+3) κ
  let A := fun x => ∑ i, ((κ*cuspDirection i x)*h x) • g i x
  let V := fun x => φ x • v x
  let P := fun x => φ x • ((Z/‖x‖) • v x)
  let X := fun x => φ x • A x
  have ch : Continuous h := Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  have mv : Integrable V := by
    simpa only [V,v,smul_smul,h] using local_weight hs.continuous hc away (fun _ _ => ch.continuousAt) u
  have mp : Integrable P := by
    have q : ∀ x : Space (2*d+3), x≠0 → ContinuousAt (fun x => (Z/‖x‖)*h x) x := fun x hx =>
      (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)).mul ch.continuousAt
    simpa only [P,v,h,smul_smul,mul_assoc] using local_weight hs.continuous hc away q u
  have mx : Integrable X := by
    have m (i : Fin (2*d+3)) : Integrable (fun x => (φ x*((κ*cuspDirection i x)*h x)) • g i x) := by
      apply local_weight hs.continuous hc away _ (g i)
      intro x hx
      exact (continuousAt_const.mul ((EuclideanSpace.proj i : Space (2*d+3) →L[ℝ] ℝ).continuous.continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx))).mul ch.continuousAt
    simpa only [X,A,Finset.smul_sum,smul_smul] using integrable_finsetSum Finset.univ (fun i _ => m i)
  have charge : κ*((2*d+3:ℕ)-1:ℝ)=2*Z := by
    dsimp only [κ]
    push_cast
    field_simp
    ring
  have vk : Integrable (fun x => κ^2 • V x) := mv.smul (κ^2)
  have tp : Integrable (fun x => (2:ℝ) • P x) := mp.smul (2:ℝ)
  have first : (∫ x, φ x • ∑ i, (κ*cuspDirection i x) • b i x)=(∫ x, X x)+κ^2 • ∫ x, V x := by
    rw [←integral_smul,←integral_add mx vk]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:Space (2*d+3))] with x hx
    change φ x • (∑ i, (κ*cuspDirection i x) • ((κ*cuspDirection i x) • (cuspGauge κ x • u x)+
      cuspGauge κ x • g i x))=X x+κ^2 • V x
    rw [angular_sum κ (⇑u) (fun i => g i) hx,smul_add,smul_comm (φ x) (κ^2)]
  have second : (∫ x, (φ x*((κ^2+κ*((2*d+3:ℕ)-1:ℝ)/‖x‖)*h x)) • u x) =
      κ^2 • (∫ x, V x)+(2:ℝ) • (∫ x, P x) := by
    rw [←integral_smul,←integral_smul,←integral_add vk tp]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    change (φ x*((κ^2+κ*((2*d+3:ℕ)-1:ℝ)/‖x‖)*h x)) • u x=κ^2 • V x+(2:ℝ) • P x
    simp only [charge,V,P,v,h,smul_smul,←add_smul]
    congr 1
    ring
  obtain ⟨s,ss,ag,eq⟩ := cusp_kinetic_punctured u g weak κ φ hs hc away
  refine ⟨s,ss,ag,?_⟩
  change (∑ i, ∫ x, part i φ x • b i x)= (∑ i, ∫ x, part i (s*φ) x • g i x) -
      (2:ℝ) • (∫ x, X x) - (∫ x, (φ x*((κ^2+κ*((2*d+3:ℕ)-1:ℝ)/‖x‖)*h x)) • u x) at eq
  rw [second] at eq
  change (1/2:ℝ) • (∑ i, ∫ x, part i φ x • b i x) +
    (∫ x, φ x • ∑ i, (κ*cuspDirection i x) • b i x) - (κ^2/2) • (∫ x, V x) =
    (1/2:ℝ) • (∑ i, ∫ x, part i (s*φ) x • g i x) - (∫ x, P x)
  rw [eq,first]
  module

end ThermalCrystals.Ground.LiftRegularity
