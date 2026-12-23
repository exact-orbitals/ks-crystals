module

public import ThermalCrystals.Ground.OneHoleShiftedExteriorForm
public import Mathlib

/-!
# Lift of an ambient Hilbert–Sobolev jet through a measurable embedding

If `I : Q →L[ℝ] K` is a measurable embedding and the levels of a jet `J` in `K` lie in the range
of `I` almost everywhere with integrable squared preimages, then the preimage jet
`JQ w = I⁻¹ (J w)` is a Hilbert–Sobolev jet in `Q`. The weak identities transfer because `I` is
continuous, linear and injective, and commutes with Bochner integrals.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground.JetLift

variable {n : ℕ} {Q K : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [MeasurableSpace K] [BorelSpace K]

omit [CompleteSpace Q] [CompleteSpace K] in
theorem memLp_preimage (I : Q →L[ℝ] K) (hI : MeasurableEmbedding I) {f : Euclid n → K}
    (hf : MemLp f 2 volume) (hint : Integrable (fun X => ‖hI.invFun (f X)‖ ^ 2) volume) :
    MemLp (fun X => hI.invFun (f X)) 2 volume := by
  have hm : AEStronglyMeasurable (fun X => hI.invFun (f X)) volume :=
    (hI.measurable_invFun.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).2 hint

omit [CompleteSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [CompleteSpace K] [BorelSpace K] in
theorem ae_comp_invFun (I : Q →L[ℝ] K) (hI : MeasurableEmbedding I) {f : Euclid n → K}
    (hr : ∀ᵐ X ∂(volume : Measure (Euclid n)), f X ∈ range I) :
    (fun X => I (hI.invFun (f X))) =ᵐ[volume] f := by
  filter_upwards [hr] with X hX
  obtain ⟨y, hy⟩ := hX
  rw [← hy, hI.leftInverse_invFun y]

omit [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] in
theorem integrable_test_smul {g : Euclid n → Q} (hg : MemLp g 2 volume) {c : Euclid n → ℝ}
    (hc : Continuous c) (hcs : HasCompactSupport c) : Integrable (fun x => c x • g x) volume :=
  (hg.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hcs

omit [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] in
theorem integrable_pairing {g : Fin n → Euclid n → Q} (hg : ∀ j, MemLp (g j) 2 volume)
    {φ : Euclid n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Euclid n) :
    Integrable (fun x => φ x • ∑ j, v j • g j x) volume := by
  have h : (fun x => φ x • ∑ j, v j • g j x) = fun x => ∑ j, (φ x * v j) • g j x := by
    funext x
    simp [Finset.smul_sum, smul_smul]
  rw [h]
  refine integrable_finsetSum _ fun j _ => ?_
  exact integrable_test_smul (hg j) (hφ.continuous.mul continuous_const)
    (hc.mul_right)

omit [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] in
theorem integrable_grad {f : Euclid n → Q} (hf : MemLp f 2 volume) {φ : Euclid n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Euclid n) :
    Integrable (fun x => (fderiv ℝ φ x v) • f x) volume := by
  have h1 : Continuous fun x => fderiv ℝ φ x v :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h2 : HasCompactSupport fun x => fderiv ℝ φ x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Euclid n →L[ℝ] ℝ => L v) (by simp)
  exact integrable_test_smul hf h1 h2

omit [BorelSpace K] in
omit [BorelSpace Q] [SecondCountableTopology Q] in
theorem weak_lift (I : Q →L[ℝ] K) (hI : MeasurableEmbedding I)
    {f : Euclid n → Q} {g : Fin n → Euclid n → Q}
    (hf : MemLp f 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hweak : HasHilbertWeakGradientN (fun x => I (f x)) (fun j x => I (g j x))) :
    HasHilbertWeakGradientN f g := by
  intro φ hφ hc v
  apply hI.injective
  have hL : I (∫ x, (fderiv ℝ φ x v) • f x) = ∫ x, (fderiv ℝ φ x v) • I (f x) := by
    rw [← ContinuousLinearMap.integral_comp_comm I (integrable_grad hf hφ hc v)]
    simp
  have hR : I (∫ x, φ x • ∑ j, v j • g j x) = ∫ x, φ x • ∑ j, v j • I (g j x) := by
    rw [← ContinuousLinearMap.integral_comp_comm I (integrable_pairing hg hφ hc v)]
    simp [map_sum]
  rw [map_neg, hL, hR]
  exact hweak φ hφ hc v

end ThermalCrystals.Ground.JetLift

namespace ThermalCrystals.Ground

open JetLift in
/-- **Lift of the one-tag jet.** -/
theorem oneHole_ambient_jet_lift :
    ∀ (n p : ℕ) (Q K : Type)
      [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
      [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
      [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
      [MeasurableSpace K] [BorelSpace K]
      (I : Q →L[ℝ] K) (hI : MeasurableEmbedding I),
      ∀ (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → K),
        IsHilbertSobolevJet p J →
        (∀ w : List (Fin n), w.length ≤ p →
          ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), J w X ∈ range I) →
        (∀ w : List (Fin n), w.length ≤ p →
          Integrable (fun X => ‖hI.invFun (J w X)‖ ^ 2)
            (volume : Measure (EuclideanSpace ℝ (Fin n)))) →
        let JQ := fun w X => hI.invFun (J w X)
        IsHilbertSobolevJet p JQ ∧
          ∀ w : List (Fin n), w.length ≤ p →
            (fun X => I (JQ w X)) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))] J w := by
  intro n p Q K iQ1 iQ2 iQ3 iQ4 iQ5 iQ6 iK1 iK2 iK3 iK4 iK5 I hI J hJ hr hi JQ
  have hmem : ∀ w : List (Fin n), w.length ≤ p → MemLp (JQ w) 2 volume := fun w hw =>
    memLp_preimage I hI (hJ.memLp w hw) (hi w hw)
  have hae : ∀ w : List (Fin n), w.length ≤ p →
      (fun X => I (JQ w X)) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))] J w := fun w hw =>
    ae_comp_invFun I hI (hr w hw)
  refine ⟨⟨hmem, fun w hw => ?_⟩, hae⟩
  apply weak_lift I hI (hmem w hw.le) (fun j => hmem (j :: w) (by simpa using hw))
  have h := hJ.weak w hw
  intro φ hφ hc v
  have e1 : ∫ x, (fderiv ℝ φ x v) • I (JQ w x) = ∫ x, (fderiv ℝ φ x v) • J w x := by
    refine integral_congr_ae ?_
    filter_upwards [hae w hw.le] with x hx
    rw [hx]
  have hall : ∀ᵐ x ∂(volume : Measure (Euclid n)), ∀ j : Fin n, I (JQ (j :: w) x) = J (j :: w) x :=
    ae_all_iff.2 fun j => hae (j :: w) (by simpa using hw)
  have e2 : ∫ x, φ x • ∑ j, v j • I (JQ (j :: w) x) = ∫ x, φ x • ∑ j, v j • J (j :: w) x := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with x hx
    simp only [hx]
  show ∫ x, (fderiv ℝ φ x v) • I (JQ w x) = -∫ x, φ x • ∑ j, v j • I (JQ (j :: w) x)
  rw [e1, e2]
  exact h φ hφ hc v

end ThermalCrystals.Ground
