import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift

/-! # Scalar y tests separate the varying receiver domain -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity
open private testAt kineticAt value_int smoothed_inner_tendsto from ThermalCrystals.Ground.LiftTensorEnergyEquation
open private derivative_pair from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift
open private scalar_mem from ThermalCrystals.Ground.PhysicalSecondTagSourceHardy

variable {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem mode_value_pair (I : Q →L[ℝ] H) (q : Column 3 Q)
    (ψ : Phys → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    inner ℝ q (energyTransverse I (yGraphTest I ψ hs hc θ)) =
      inner ℝ (yProbe ψ q) θ := by
  have hi := ((Lp.memLp q).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hs.continuous hc
  change inner ℝ q (jetColumn (fun y => ψ y • θ)) = _
  rw [L2.inner_def]
  change _ = (innerSLFlip ℝ θ) (∫ y, ψ y • q y)
  rw [← (innerSLFlip ℝ θ).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae (scalar_mem hs.continuous hc θ)] with y e
  rw [e]
  change inner ℝ (q y) (ψ y • θ) = inner ℝ (ψ y • q y) θ
  rw [real_inner_smul_left,real_inner_smul_right]

set_option maxHeartbeats 950000 in
/-- A graph functional vanishing on all scalar tensors vanishes on the
whole graph. The tested y equation is already localized inside the
source, so translated kernels need no constraint on their centres. -/
private theorem mode_core_zero (I : Q →L[ℝ] H) (w : energyGraph 3 I)
    (h : ∀ (ψ : Phys → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q),
      inner ℝ w (yGraphTest I ψ hs hc θ) = 0) : w = 0 := by
  let u := energyTransverse I w
  let v := energyValue I w
  let g := fun i => energyGradient I i w
  have values : ⇑v =ᵐ[volume] fun y => I (u y) := I.coeFn_compLpL u
  have pair (k : ℕ) (i : Fin 3) : Integrable (kineticAt k i (g i) v) ∧
      (∫ y, kineticAt k i (g i) v y) = inner ℝ (jetColumn (smoothRow k (g i))) (g i) :=
    kernel_gradient_pair k (g i) v g (energyValue_gradient I w) i
  have zero (k : ℕ) : inner ℝ (jetColumn (smoothRow k u)) u +
      (1/2:ℝ) * (∑ i, inner ℝ (jetColumn (smoothRow k (g i))) (g i)) = 0 := by
    have ae : (fun y => testAt k u u y + (1/2:ℝ) * ∑ i, kineticAt k i (g i) v y) =ᵐ[volume]
        fun _ => (0:ℝ) := by
      filter_upwards [values] with y e
      have a := h (translatedKernel k y) (translatedKernel_smooth k y)
        (translatedKernel_compact k y) (u y)
      rw [energy_inner,mode_value_pair] at a
      simp only [derivative_pair] at a
      simpa only [testAt, kineticAt, e, g, u, yProbe, yTestDerivative, yAxis] using a
    have integ := integral_congr_ae ae
    have mt : Integrable (fun y => ∑ i, kineticAt k i (g i) v y) :=
      integrable_finsetSum _ (fun i _ => (pair k i).1)
    rw [integral_add (value_int k u u).1 (mt.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ => (pair k i).1), (value_int k u u).2, integral_zero] at integ
    simpa only [(pair k _).2] using integ
  have grad : Tendsto (fun k => ∑ i, inner ℝ (jetColumn (smoothRow k (g i))) (g i))
      atTop (𝓝 (∑ i, inner ℝ (g i) (g i))) :=
    tendsto_finsetSum _ (fun i _ => smoothed_inner_tendsto (g i) (g i))
  have lim := (smoothed_inner_tendsto u u).add (grad.const_mul (1/2:ℝ))
  have e : inner ℝ w w = 0 := by
    rw [energy_inner]
    exact tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds (.of_forall zero)
  rw [real_inner_self_eq_norm_sq] at e
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)

private theorem mode_transport_separating {A B T : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (R : A ≃L[ℝ] B) (test : T → B)
    (sep : ∀ w : B, (∀ t, inner ℝ w (test t) = 0) → w = 0)
    (z : A) (h : ∀ t, inner ℝ z (R.symm (test t)) = 0) : z = 0 := by
  let L : B →L[ℝ] A := R.symm.toContinuousLinearMap
  have vanishes (t : T) : inner ℝ (L.adjoint z) (test t) = 0 :=
    (adjoint_inner_left L (test t) z).trans (h t)
  have e : L.adjoint z = 0 := sep _ vanishes
  apply ext_inner_right ℝ
  intro a
  have eq : L (R a) = a := R.symm_apply_apply a
  have q := congrArg (fun v : B => inner ℝ v (R a)) e
  change inner ℝ (L.adjoint z) (R a) = inner ℝ (0 : B) (R a) at q
  rw [adjoint_inner_left,eq,inner_zero_left] at q
  rw [q,inner_zero_left]

/-- Transfer the separating family by the true varying-domain
isomorphism. No bound on its inverse enters any source budget. -/
theorem m1_mode_core (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I) (z : E)
    (h : ∀ (ψ : Phys → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q),
      inner ℝ z (R.symm (yGraphTest I ψ hs hc θ)) = 0) : z = 0 := by
  let Tests := {φ : Phys → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ} × Q
  let test (t : Tests) : energyGraph 3 I := yGraphTest I t.1.val t.1.property.1 t.1.property.2 t.2
  have sep (w : energyGraph 3 I) (zero : ∀ t, inner ℝ w (test t) = 0) : w = 0 :=
    mode_core_zero I w (fun ψ hs hc θ => zero (⟨ψ,hs,hc⟩,θ))
  have hz (t : Tests) : inner ℝ z (R.symm (test t)) = 0 :=
    h t.1.val t.1.property.1 t.1.property.2 t.2
  have provided := mode_transport_separating R test sep z hz
  exact provided

end ThermalCrystals.Ground.LiftRegularity
