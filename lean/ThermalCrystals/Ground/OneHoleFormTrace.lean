module

public import ThermalCrystals.Ground.OneHoleShiftedExteriorForm
public import ThermalCrystals.Ground.OneHoleTraceReduction
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.Ground.SphereAntipode
public import ThermalCrystals.Ground.ConormalLinearModes
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import ThermalCrystals.Ground.MixedJetOrders
public import ThermalCrystals.Ground.MixedReflection
public import ThermalCrystals.Ground.TwoTagSymbolBounds
public import ThermalCrystals.Ground.TwoHoleShellRatesBaseRate
public import ThermalCrystals.Ground.OneHoleJetTop

/-! # Shifted-form trace bounds for a one-hole form-space jet -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace

namespace ThermalCrystals.Ground


variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

theorem secondCountable_of_injective_hilbert_map
    {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]
    (I : Q →L[ℂ] K) (hi : Function.Injective I) : SecondCountableTopology Q := by
  have hTop : I.adjoint.toLinearMap.range.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr (by
      rw [I.adjoint.orthogonal_range, I.adjoint_adjoint]
      exact LinearMap.ker_eq_bot.mpr hi)
  have hDense : DenseRange (I.adjoint : K → Q) := by
    intro q
    change q ∈ closure (I.adjoint.toLinearMap.range : Set Q)
    rw [← Submodule.topologicalClosure_coe, hTop]
    simp
  let _ : SeparableSpace Q := hDense.separableSpace I.adjoint.continuous
  infer_instance

theorem oneHoleShiftedExteriorForm_secondCountable (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (receiver : Cell) (width shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g receiver width shift) :
    SecondCountableTopology Q.Carrier :=
  secondCountable_of_injective_hilbert_map Q.evaluation Q.evaluation_injective

/-- A uniform radial jet in the shifted-form norm gives the energy and domain lines of the harmonic
trace asymptotics statement. The form-space evaluation of the zero value is the trace. -/
theorem oneHole_form_trace_of_radial_jet (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
        (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (a : Fin (2 * k + 1))
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (shift : ℝ)
        (Q : E.OneHoleShiftedExteriorForm g (Interacting.reducePosition (Λ.supercell l hl) c)
          (δ / (l : ℝ)) shift),
        let _ : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.rclikeToReal ℂ Q.Carrier
        ∀ (J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k → Q.Carrier)
          (r t₀ B : ℝ), t₀ < r → t₀ ≤ 1 →
          IsHilbertSobolevJet (k + 3) J →
          (∃ V : ℝ → Q.Carrier,
            J [] =ᵐ[(volume : Measure (MixedSobolev.PartialWaveSpace k))] fun X => V ‖X‖) →
          (∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), X ∈ ball 0 r →
            Q.evaluation (J [] X) = oneHoleMaskedLiftedProfile E c Z δ k a X) →
          Q.evaluation (hilbertRep (J []) 0) = oneHoleMaskedTrace E c Z δ k a →
          hilbertJetNormSq J (k + 3) ≤ B →
          let S := Λ.supercell l hl
          let n := spectators M l
          let receiver := Interacting.reducePosition S c
          let κ := twoHoleKappa Z k
          let z := oneHoleMaskedTrace E c Z δ k a
          let b := oneHoleSmoothMask S n receiver (δ / (l : ℝ))
          ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 t₀ →
            let d_t := ((t ^ k)⁻¹ * Real.exp (κ * t)) • b (oneHoleRadialMoment E c k a t) - z
            SpectatorFormDomain E receiver d_t ∧
            0 ≤ Transport.holeForm E receiver d_t + shift * ‖d_t‖ ^ 2 ∧
            Transport.holeForm E receiver d_t + shift * ‖d_t‖ ^ 2 ≤ A * B * t := by
  obtain ⟨A, hA, hEven⟩ := jet_even.{0} (2 * k + 3) (k + 3) (by omega)
  refine ⟨A, hA, ?_⟩
  intro Λ M l hl E c Z δ a g shift Q
  dsimp only
  let _ : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.rclikeToReal ℂ Q.Carrier
  intro J r t₀ B hr ht₀ hJ hRadial hProfile hZero hB
  let S := Λ.supercell l hl
  let n := spectators M l
  let receiver := Interacting.reducePosition S c
  let κ := twoHoleKappa Z k
  let b := oneHoleSmoothMask S n receiver (δ / (l : ℝ))
  let F (t : ℝ) : ColumnSpace S n :=
    ((t ^ k)⁻¹ * Real.exp (κ * t)) • b (oneHoleRadialMoment E c k a t)
  let rep := hilbertRep (J [])
  let e₀ : MixedSobolev.PartialWaveSpace k := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hRadius (t : ℝ) (ht : 0 ≤ t) : ‖t • e₀‖ = t := by
    simp [norm_smul, he₀, Real.norm_of_nonneg ht]
  have ⟨hContinuous, hRep⟩ :=
    sobolevEmbed_continuous_ae hJ (show 2 * k + 3 < 2 * (k + 3) by omega)
  have hRepRadial := jet_radial (2 * k + 3) (k + 3) (by omega) Q.Carrier J hJ hRadial
  have hF : StronglyMeasurable F :=
    ((measurable_id.pow_const k).inv.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).stronglyMeasurable.smul
      (b.continuous.comp_stronglyMeasurable (stronglyMeasurable_oneHoleRadialMoment E c k a))
  have hG : Continuous fun t : ℝ => Q.evaluation (rep (t • e₀)) :=
    Q.evaluation.continuous.comp (hContinuous.comp (continuous_id.smul continuous_const))
  have hEq : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), ‖X‖ < r →
      F ‖X‖ = Q.evaluation (rep (‖X‖ • e₀)) := by
    filter_upwards [hRep, hProfile] with X hX hP hXr
    have hDefinition : F ‖X‖ = oneHoleMaskedLiftedProfile E c Z δ k a X := by
      simp only [F, oneHoleMaskedLiftedProfile, oneHoleLiftedProfile, κ, b, S, n, receiver,
        ContinuousLinearMap.map_smul_of_tower]
      rw [mul_comm]
    rw [hDefinition, ← hP (mem_ball_zero_iff.mpr hXr), ← hX]
    exact congrArg Q.evaluation (hRepRadial X _ (hRadius ‖X‖ (norm_nonneg X)).symm)
  have hAe := ae_radial_eq_on_Ioc hF hG.stronglyMeasurable hr hEq
  filter_upwards [hAe] with t ht hI
  let u := rep (t • e₀) - rep 0
  have hEval : Q.evaluation u = F t - oneHoleMaskedTrace E c Z δ k a := by
    dsimp only [u]
    rw [map_sub, ← ht hI, hZero]
  change SpectatorFormDomain E receiver (F t - oneHoleMaskedTrace E c Z δ k a) ∧ _
  rw [← hEval, ← OneHoleJetTop.norm_sq_eq_holeForm E g receiver (δ / (l : ℝ)) shift Q u]
  have hu : OneHoleFormDomain receiver (δ / (l : ℝ)) (Q.evaluation u) := by
    have h := mem_range_self (f := Q.evaluation) u
    rwa [Q.range_eq] at h
  refine ⟨hu.toSpectatorFormDomain E receiver receiver _, sq_nonneg _, ?_⟩
  have ht0 : 0 ≤ t := hI.1.le
  have ht1 : t ≤ 1 := hI.2.trans ht₀
  have hCube : t ^ 3 ≤ t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left ht0 (pow_le_one₀ ht0 ht1)
  have hB0 : 0 ≤ B := (hilbertJetNormSq_nonneg J (k + 3)).trans hB
  have hBound := (hEven Q.Carrier J hJ (even_of_radial hRadial)).2 (t • e₀)
  rw [hRadius t ht0] at hBound
  calc
    ‖u‖ ^ 2 ≤ A * t ^ 3 * hilbertJetNormSq J (k + 3) := hBound
    _ ≤ A * t ^ 3 * B := mul_le_mul_of_nonneg_left hB (mul_nonneg hA (pow_nonneg ht0 3))
    _ = A * B * t ^ 3 := by ring
    _ ≤ A * B * t := mul_le_mul_of_nonneg_left hCube (mul_nonneg hA hB0)

theorem hilbertJetNormSq_le_level_bound {n p : ℕ} {H : Type}
    [NormedAddCommGroup H] (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (B : ℝ)
    (hB : ∀ w : List (Fin n), w.length ≤ p →
      (∫ X, ‖J w X‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ B) :
    hilbertJetNormSq J p ≤ (∑ i ∈ Finset.range (p + 1), (n : ℝ) ^ i) * B := by
  have hLevel (i : ℕ) : ∀ w : List (Fin n), i + w.length ≤ p →
      hardyJetIntegral J i w ≤ (n : ℝ) ^ i * B := by
    induction i with
    | zero =>
      intro w hw
      simpa only [hardyJetIntegral, pow_zero, one_mul, zero_add] using
        hB w (by simpa only [zero_add] using hw)
    | succ i ih =>
      intro w hw
      calc
        hardyJetIntegral J (i + 1) w ≤ ∑ _ : Fin n, (n : ℝ) ^ i * B :=
          Finset.sum_le_sum fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega)
        _ = (n : ℝ) ^ (i + 1) * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [pow_succ']
          ring
  rw [hilbertJetNormSq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => hLevel i [] (by
    simpa only [List.length_nil, add_zero] using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end ThermalCrystals.Ground
