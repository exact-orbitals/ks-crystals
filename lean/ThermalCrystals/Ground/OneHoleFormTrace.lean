import ThermalCrystals.Ground.OneHoleTraceFormStatements
import ThermalCrystals.Ground.OneHoleTraceReduction
import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TwoHoleShellRatesBaseRate

/-! # Shifted-form trace bounds for a one-hole form-space jet -/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

open private ae_radial_eq_on_Ioc stronglyMeasurable_oneHoleRadialMoment
  from ThermalCrystals.Ground.OneHoleTraceReduction

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem secondCountable_of_injective_hilbert_map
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

private theorem oneHoleShiftedExteriorForm_secondCountable (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (receiver : Cell) (width shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g receiver width shift) :
    SecondCountableTopology Q.Carrier := by
  have hPair : E.oneHoleShiftedFormPair g receiver
      (shift + oneHoleNuclearPart M l hl g receiver 0) 0 0 0 = 0 := by
    simpa only [map_zero, inner_zero_left] using (Q.represents 0 0).symm
  exact secondCountable_of_injective_hilbert_map Q.evaluation (Q.evaluation_injective hPair)

private theorem oneHoleShiftedExteriorForm_norm_sq (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (receiver : Cell) (width shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g receiver width shift)
    (u : Q.Carrier) :
    ‖u‖ ^ 2 = Transport.holeForm E receiver (Q.evaluation u) + shift * ‖Q.evaluation u‖ ^ 2 := by
  have hu : OneHoleFormDomain receiver width (Q.evaluation u) := by
    have h := mem_range_self (f := Q.evaluation) u
    rwa [Q.range_eq] at h
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Q.represents]
  change (E.oneHoleShiftedFormPair g receiver
    (shift + oneHoleNuclearPart M l hl g receiver 0) 0 (Q.evaluation u) (Q.evaluation u)).re = _
  rw [E.re_oneHoleShiftedFormPair g receiver width _ 0 hu,
    E.oneHoleRegularForm_zero_eq_holeForm g receiver width hu]
  ring

/-- A uniform radial jet in the shifted-form norm gives the energy and domain
lines of the harmonic trace asymptotics statement. The form-space evaluation of the zero value is the frozen trace. -/
theorem oneHole_form_trace_of_radial_jet (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
        (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (a : Fin (2 * k + 1))
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (shift : ℝ)
        (Q : E.OneHoleShiftedExteriorForm g (Transport.cellPoint (Λ.supercell l hl) c)
          (δ / (l : ℝ)) shift),
        let _ : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.rclikeToReal ℂ Q.Carrier
        ∀ (J : List (Fin (2 * k + 3)) → PartialWaveSpace k → Q.Carrier)
          (r t₀ B : ℝ), t₀ < r → t₀ ≤ 1 →
          IsHilbertSobolevJet (k + 3) J →
          (∃ V : ℝ → Q.Carrier,
            J [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => V ‖X‖) →
          (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r →
            Q.evaluation (J [] X) = oneHoleMaskedLiftedProfile E c Z δ k a X) →
          Q.evaluation (hilbertRep (J []) 0) = oneHoleMaskedTrace E c Z δ k a →
          hilbertJetNormSq J (k + 3) ≤ B →
          let S := Λ.supercell l hl
          let n := spectators M l
          let receiver := Transport.cellPoint S c
          let κ := oneHoleCuspRate Z k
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
  let receiver := Transport.cellPoint S c
  let κ := oneHoleCuspRate Z k
  let b := oneHoleSmoothMask S n receiver (δ / (l : ℝ))
  let F (t : ℝ) : ColumnSpace S n :=
    ((t ^ k)⁻¹ * Real.exp (κ * t)) • b (oneHoleRadialMoment E c k a t)
  let rep := hilbertRep (J [])
  let e₀ : PartialWaveSpace k := EuclideanSpace.single 0 1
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
  have hEq : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), ‖X‖ < r →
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
  rw [← hEval, ← oneHoleShiftedExteriorForm_norm_sq E g receiver (δ / (l : ℝ)) shift Q u]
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
  have hBound := (hEven Q.Carrier J hJ (even_of_radial hRadial)).2.2 (t • e₀)
  rw [hRadius t ht0] at hBound
  calc
    ‖u‖ ^ 2 ≤ A * t ^ 3 * hilbertJetNormSq J (k + 3) := hBound
    _ ≤ A * t ^ 3 * B := mul_le_mul_of_nonneg_left hB (mul_nonneg hA (pow_nonneg ht0 3))
    _ = A * B * t ^ 3 := by ring
    _ ≤ A * B * t := mul_le_mul_of_nonneg_left hCube (mul_nonneg hA hB0)

private theorem hilbertJetNormSq_le_level_bound {n p : ℕ} {H : Type}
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

/-- The ambient jet input and the two form-space premises give the
exact frozen harmonic trace asymptotics statement. The common shifted form is chosen before the supercell. -/
theorem oneHole_harmonic_trace_asymptotics_of_trace_jet
    (hRealize : oneHole_shifted_form_realization_statement)
    (hLift : oneHole_ambient_jet_lift_statement)
    (hJet : oneHole_trace_jet_statement) :
    oneHole_harmonic_trace_asymptotics_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨r, C_K, C_Q, C_H, L₀, hr, hrρ, hCK, hCQ, hCH, hData⟩ := hJet M c ρ_c Z δ hc hδ k
  obtain ⟨s₀, Lf, hs₀, hForm⟩ := hRealize M c δ hδ
  obtain ⟨A_K, -, hColumn⟩ := oneHole_column_trace_of_radial_jet k
  obtain ⟨A_Q, -, hEnergy⟩ := oneHole_form_trace_of_radial_jet k
  let t₀ := min (r / 2) 1
  have ht₀ : 0 < t₀ := lt_min (half_pos hr) zero_lt_one
  have ht₀r : t₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have ht₀1 : t₀ ≤ 1 := min_le_right _ _
  let shift := max C_H s₀
  let B := (∑ i ∈ Finset.range (k + 4), ((2 * k + 3 : ℕ) : ℝ) ^ i) *
    (C_Q + (shift - C_H) * C_K)
  let C := max (Real.sqrt C_K) (Real.sqrt (A_K * C_K))
  let D := max C_Q (A_Q * B)
  refine ⟨t₀, C, D, shift, max L₀ Lf, ht₀, ht₀r.le.trans hrρ,
    (Real.sqrt_nonneg _).trans (le_max_left _ _), hCQ.trans (le_max_left _ _),
    hCH.trans (le_max_left _ _), ?_⟩
  intro l hl hLarge E a
  obtain ⟨hzK, hzDomain, hzQ, J, hJ, hRadial, hProfile, hZero, hNorm, hLevels⟩ :=
    hData l hl ((le_max_left L₀ Lf).trans hLarge) E a
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  obtain ⟨Q⟩ := hForm l hl ((le_max_right L₀ Lf).trans hLarge) E g shift (le_max_right _ _)
  let S := Λ.supercell l hl
  let n := spectators M l
  let receiver := Transport.cellPoint S c
  let width := δ / (l : ℝ)
  let z := oneHoleMaskedTrace E c Z δ k a
  let _ : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.rclikeToReal ℂ Q.Carrier
  let _ : SecondCountableTopology Q.Carrier :=
    oneHoleShiftedExteriorForm_secondCountable E g receiver width shift Q
  let _ : MeasurableSpace Q.Carrier := borel Q.Carrier
  let _ : BorelSpace Q.Carrier := ⟨rfl⟩
  let _ : MeasurableSpace (ColumnSpace S n) := borel (ColumnSpace S n)
  let _ : BorelSpace (ColumnSpace S n) := ⟨rfl⟩
  let I := Q.evaluation.restrictScalars ℝ
  have hPair : E.oneHoleShiftedFormPair g receiver
      (shift + oneHoleNuclearPart M l hl g receiver 0) 0 0 0 = 0 := by
    simpa only [map_zero, inner_zero_left] using (Q.represents 0 0).symm
  have hI : MeasurableEmbedding I := I.continuous.measurableEmbedding (Q.evaluation_injective hPair)
  let JQ (w : List (Fin (2 * k + 3))) (X : PartialWaveSpace k) := hI.invFun (J w X)
  have hShort : IsHilbertSobolevJet (k + 3) J := by
    simpa only [List.append_nil] using hJ.from_component (i := k + 3) [] (by simp)
  have hRange (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), J w X ∈ range I := by
    change ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), J w X ∈ range Q.evaluation
    rw [Q.range_eq]
    exact (hLevels w hw).1
  let shiftDiff := shift - C_H
  have hShiftDiff : 0 ≤ shiftDiff := sub_nonneg.mpr (le_max_left _ _)
  have hMassInt (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      Integrable (fun X => ‖J w X‖ ^ 2) (volume : Measure (PartialWaveSpace k)) :=
    (memLp_two_iff_integrable_sq_norm (hShort.memLp w hw).aestronglyMeasurable).mp
      (hShort.memLp w hw)
  have hEnergyEq (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      (fun X => ‖JQ w X‖ ^ 2) =ᵐ[(volume : Measure (PartialWaveSpace k))]
        fun X => (Transport.holeForm E receiver (J w X) + C_H * ‖J w X‖ ^ 2) +
          shiftDiff * ‖J w X‖ ^ 2 := by
    filter_upwards [hRange w hw] with X hX
    have hEval : Q.evaluation (JQ w X) = J w X := hI.leftInverse_invFun.rightInvOn_range hX
    rw [oneHoleShiftedExteriorForm_norm_sq E g receiver width shift Q, hEval]
    dsimp only [shiftDiff]
    ring
  have hLiftInt (w : List (Fin (2 * k + 3))) (hw : w.length ≤ k + 3) :
      Integrable (fun X => ‖JQ w X‖ ^ 2) (volume : Measure (PartialWaveSpace k)) :=
    ((hLevels w hw).2.1.add ((hMassInt w hw).const_mul shiftDiff)).congr (hEnergyEq w hw).symm
  obtain ⟨hJQ, hQK⟩ := hLift (2 * k + 3) (k + 3) Q.Carrier (ColumnSpace S n)
    I hI J hShort hRange hLiftInt
  have hQNorm : hilbertJetNormSq JQ (k + 3) ≤ B := by
    unfold B
    apply hilbertJetNormSq_le_level_bound
    intro w hw
    rw [integral_congr_ae (hEnergyEq w hw),
      integral_add (hLevels w hw).2.1 ((hMassInt w hw).const_mul shiftDiff), integral_const_mul]
    have hMass : (∫ X : PartialWaveSpace k, ‖J w X‖ ^ 2) ≤ C_K := by
      calc
        _ = hardyJetIntegral J 0 (w ++ []) := by simp only [hardyJetIntegral, List.append_nil]
        _ ≤ hardyJetIntegral J (0 + w.length) [] := ShellRates.hardyJetIntegral_word_le J w [] 0
        _ ≤ hilbertJetNormSq J (k + 4) := hardyJetIntegral_le_hilbertJetNormSq J (by omega)
        _ ≤ C_K := hNorm
    exact add_le_add (hLevels w hw).2.2 (mul_le_mul_of_nonneg_left hMass hShiftDiff)
  obtain ⟨V, hV⟩ := hRadial
  have hQRadial : ∃ W : ℝ → Q.Carrier,
      JQ [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => W ‖X‖ :=
    ⟨hI.invFun ∘ V, hV.fun_comp hI.invFun⟩
  have hQProfile : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r →
      Q.evaluation (JQ [] X) = oneHoleMaskedLiftedProfile E c Z δ k a X := by
    filter_upwards [hQK [] (by simp), hProfile] with X hX hP hBall
    exact hX.trans (hP hBall)
  have ⟨hQContinuous, hQRep⟩ :=
    sobolevEmbed_continuous_ae hJQ (show 2 * k + 3 < 2 * (k + 3) by omega)
  have hQZero : Q.evaluation (hilbertRep (JQ []) 0) = z := by
    have eq := (hilbertRep_map_clm I (JQ []) hQContinuous hQRep).symm.trans
      (hilbertRep_congr_ae (hQK [] (by simp)))
    exact (congrFun eq 0).trans hZero
  obtain ⟨hPoint, hColumns⟩ :=
    hColumn E c hc.charge_nonneg hδ a J r t₀ C_K ht₀r hJ ⟨V, hV⟩ hProfile hZero hNorm
  have hFormTrace := hEnergy E c Z δ a g shift Q JQ r t₀ B ht₀r ht₀1 hJQ hQRadial
    hQProfile hQZero hQNorm
  have hZ : ‖z‖ ≤ C := by
    have hz : ‖z‖ ≤ Real.sqrt C_K :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hCK])
    exact hz.trans (le_max_left _ _)
  refine ⟨hZ, hzDomain, hzQ.trans (le_max_left _ _), fun X hX => ?_, ?_⟩
  · exact (hPoint X hX).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · filter_upwards [hColumns, hFormTrace] with t hCol hFormT ht
    obtain ⟨_, hs, hh⟩ := hCol ht
    obtain ⟨hd, hf0, hf⟩ := hFormT ht
    have hPow : 0 ≤ t ^ ((k : ℝ) + 3 / 2) := Real.rpow_nonneg ht.1.le _
    have hEnlarge := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt C_K)
      (Real.sqrt (A_K * C_K))) hPow
    exact ⟨hs.trans hEnlarge, hh.trans hEnlarge, hd, hf0,
      hf.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1.le)⟩

/-- The jet input gives the jet, trace mass, and trace form bound appearing
in the physical cell clause of Statement (2). -/
theorem oneHole_lifted_jet_of_trace_jet (hJet : oneHole_trace_jet_statement) :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ),
        ∃ (r_lift C_K C_Q C_H : ℝ) (L₀ : ℕ),
          0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C_K ∧ 0 ≤ C_Q ∧ 0 ≤ C_H ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let z := oneHoleMaskedTrace E c Z δ k a
            (∃ J : List (Fin (2 * k + 3)) → PartialWaveSpace k → ColumnSpace S n,
              IsHilbertSobolevJet (k + 4) J ∧
              (∃ V : ℝ → ColumnSpace S n,
                J [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => V ‖X‖) ∧
              (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
                X ∈ ball (0 : PartialWaveSpace k) r_lift →
                  J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X) ∧
              hilbertRep (J []) 0 = z ∧
              hilbertJetNormSq J (k + 4) ≤ C_K ∧
              (∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
                (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
                  SpectatorFormDomain E (Transport.cellPoint S c) (J w X)) ∧
                ∫ X : PartialWaveSpace k,
                  (Transport.holeForm E (Transport.cellPoint S c) (J w X) +
                    C_H * ‖J w X‖ ^ 2) ≤ C_Q)) ∧
            ‖z‖ ^ 2 ≤ C_K ∧
            |Transport.holeForm E (Transport.cellPoint S c) z| ≤ C_Q := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨r, C_K, C_Q, C_H, L₀, hr, hrρ, hCK, hCQ, hCH, hData⟩ := hJet M c ρ_c Z δ hc hδ k
  refine ⟨r, C_K, C_Q, C_H, L₀, hr, hrρ, hCK, hCQ, hCH, ?_⟩
  intro l hl hLarge E a
  obtain ⟨hzK, -, hzQ, J, hJ, hRadial, hProfile, hZero, hNorm, hLevels⟩ := hData l hl hLarge E a
  refine ⟨⟨J, hJ, hRadial, hProfile, hZero, hNorm, ?_⟩, hzK, hzQ⟩
  intro w hw
  obtain ⟨hDomain, -, hBound⟩ := hLevels w hw
  exact ⟨hDomain.mono fun _ h => h.toSpectatorFormDomain E _ _ _, hBound⟩

end ThermalCrystals.Ground
