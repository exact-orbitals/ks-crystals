import ThermalCrystals.Ground.OneHoleJetCoreStatements
import ThermalCrystals.Ground.SobolevTraceEmbedding

/-! # The one-hole trace jet from lifted regularity

`oneHole_trace_jet_of_lifted_regularity` proves `oneHole_trace_jet_statement` from three inputs:
the form realization `oneHole_shifted_form_realization_statement`, the jet lift
`oneHole_ambient_jet_lift_statement` and the lifted regularity
`oneHole_lifted_regularity_statement`.

The jet of the statement is the smooth mask `b = oneHoleSmoothMask (δ / l)` applied to the jet `J`
of the inner lifted profile. The mask absorbs the inner sharp mask, so the base agrees with the
masked lifted profile near the origin, and the trace is `b` of the continuous representative of
`J []` at the origin. The diagonal shift of the statement is the uniform shift `shift₀` of the
realization `Q`. On the form domain the realization norm is `‖u‖² = holeForm (ev u) + shift₀ ‖ev u‖²`.
The masked levels through order `k + 3` therefore lift to a `Q`-valued jet. Its representative at
the origin evaluates to the trace and bounds the hole form of the trace by the Sobolev embedding.
-/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

namespace OneHoleJetTop

/-! ## Generic facts -/

section Generic

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

/-- A jet of order `p` is a jet of every lower order. -/
theorem isHilbertSobolevJet_of_le [InnerProductSpace ℝ H] {p q : ℕ} {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : IsHilbertSobolevJet p J) (hqp : q ≤ p) : IsHilbertSobolevJet q J :=
  ⟨fun w hw => hJ.memLp w (hw.trans hqp), fun w hw => hJ.weak w (lt_of_lt_of_le hw hqp)⟩

/-- The squared `L²` norm of one level is bounded by the seminorm of its order. -/
theorem integral_norm_sq_le_hardy (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ∀ (v w : List (Fin n)) (q : ℕ),
      hardyJetIntegral J q (v ++ w) ≤ hardyJetIntegral J (q + v.length) w
  | [], w, q => by simp
  | i :: v, w, q => by
      have h1 : hardyJetIntegral J q (i :: (v ++ w)) ≤ hardyJetIntegral J (q + 1) (v ++ w) :=
        Finset.single_le_sum (f := fun j => hardyJetIntegral J q (j :: (v ++ w)))
          (fun _ _ => hardyJetIntegral_nonneg _ _ _) (Finset.mem_univ i)
      refine h1.trans ?_
      rw [List.length_cons, show q + (v.length + 1) = q + 1 + v.length by omega]
      exact integral_norm_sq_le_hardy J v w (q + 1)

/-- The level `w` has squared `L²` norm at most the full norm through any order `p ≥ |w|`. -/
theorem integral_level_le_normSq (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H)
    {p : ℕ} (w : List (Fin n)) (hw : w.length ≤ p) :
    (∫ X, ‖J w X‖ ^ 2) ≤ hilbertJetNormSq J p := by
  have h := integral_norm_sq_le_hardy J w [] 0
  rw [List.append_nil, zero_add] at h
  exact h.trans (hardyJetIntegral_le_hilbertJetNormSq J hw)

/-- A uniform bound on the levels through order `p` bounds each seminorm. -/
theorem hardyJetIntegral_le_pow (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) {p : ℕ}
    {B : ℝ} (hB : ∀ u : List (Fin n), u.length ≤ p → (∫ X, ‖J u X‖ ^ 2) ≤ B) :
    ∀ (i : ℕ) (w : List (Fin n)), i + w.length ≤ p →
      hardyJetIntegral J i w ≤ (n : ℝ) ^ i * B
  | 0, w, h => by simpa [hardyJetIntegral] using hB w (by omega)
  | i + 1, w, h => by
      change ∑ j, hardyJetIntegral J i (j :: w) ≤ _
      calc ∑ j, hardyJetIntegral J i (j :: w) ≤ ∑ _j : Fin n, (n : ℝ) ^ i * B :=
            Finset.sum_le_sum fun j _ =>
              hardyJetIntegral_le_pow J hB i (j :: w) (by simp only [List.length_cons]; omega)
        _ = (n : ℝ) ^ (i + 1) * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
            ring

end Generic

/-- A complex Hilbert space with a continuous injective linear map into a separable Hilbert space
is separable: the adjoint has dense range. -/
theorem separableSpace_of_injective {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (T : Q →L[ℂ] K) (hT : Function.Injective T) :
    TopologicalSpace.SeparableSpace Q := by
  have hker : LinearMap.ker (T : Q →ₗ[ℂ] K) = ⊥ := LinearMap.ker_eq_bot.mpr hT
  have hcl : (LinearMap.range ((ContinuousLinearMap.adjoint T : K →L[ℂ] Q) :
      K →ₗ[ℂ] Q)).topologicalClosure = ⊤ := by
    rw [← ContinuousLinearMap.orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]
  have hd : DenseRange (ContinuousLinearMap.adjoint T) := by
    have h := Submodule.dense_iff_topologicalClosure_eq_top.mpr hcl
    simpa [DenseRange, LinearMap.coe_range] using h
  exact hd.separableSpace (ContinuousLinearMap.adjoint T).continuous

/-- The evaluation of a norming realization is injective. -/
theorem NormingFormRealization.evaluation_injective {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {domain : Set K} {pair : K → K → ℂ}
    (Q : NormingFormRealization K domain pair) : Function.Injective Q.evaluation := by
  intro x y h
  have h0 : Q.evaluation (x - y) = Q.evaluation 0 := by rw [map_sub, h, sub_self, map_zero]
  have hxy := Q.represents (x - y) (x - y)
  rw [h0, ← Q.represents 0 0, inner_zero_left] at hxy
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hxy)

/-- On the one-hole form domain the realization norm is the hole form plus the shift. -/
theorem norm_sq_eq_holeForm {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (receiver : Cell) (width shift : ℝ)
    (Q : E.OneHoleShiftedExteriorForm g receiver width shift) (u : Q.Carrier) :
    ‖u‖ ^ 2 = Transport.holeForm E receiver (Q.evaluation u) +
      shift * ‖Q.evaluation u‖ ^ 2 := by
  have hv : OneHoleFormDomain receiver width (Q.evaluation u) := by
    have h : Q.evaluation u ∈ Set.range Q.evaluation := Set.mem_range_self u
    rw [Q.range_eq] at h
    exact h
  have h1 : ‖u‖ ^ 2 = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  rw [h1, Q.represents, E.re_oneHoleShiftedFormPair g receiver width _ 0 hv,
    E.oneHoleRegularForm_zero_eq_holeForm g receiver width hv]
  ring

/-! ## One cell -/

section Cell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The conclusion of `oneHole_trace_jet_statement` at one cell, from the lifted regularity at
that cell and a realization at the shift `C_H`. -/
theorem cell_of_lifted (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (a : Fin (2 * k + 1)) {r_lift C_K C_F C_H C₃ C₄ : ℝ} (hr : 0 < r_lift) (hC_H : 0 ≤ C_H)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hemb₃ : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin (2 * k + 3)) → PartialWaveSpace k → H),
      IsHilbertSobolevJet (k + 3) J →
        Continuous (hilbertRep (J [])) ∧
        hilbertRep (J []) =ᵐ[(volume : Measure (PartialWaveSpace k))] J [] ∧
        ∀ R : ℝ, 0 < R → ∀ x, ‖hilbertRep (J []) x‖ ^ 2 ≤
          C₃ * (R ^ (2 * k + 3) * hardyJetIntegral J 0 [] +
            hardyJetIntegral J (k + 3) [] / R ^ (2 * (k + 3) - (2 * k + 3))))
    (hemb₄ : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin (2 * k + 3)) → PartialWaveSpace k → H),
      IsHilbertSobolevJet (k + 4) J →
        Continuous (hilbertRep (J [])) ∧
        hilbertRep (J []) =ᵐ[(volume : Measure (PartialWaveSpace k))] J [] ∧
        ∀ R : ℝ, 0 < R → ∀ x, ‖hilbertRep (J []) x‖ ^ 2 ≤
          C₄ * (R ^ (2 * k + 3) * hardyJetIntegral J 0 [] +
            hardyJetIntegral J (k + 4) [] / R ^ (2 * (k + 4) - (2 * k + 3))))
    (hLift : oneHole_ambient_jet_lift_statement)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (Q : E.OneHoleShiftedExteriorForm g (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
      C_H)
    (J : List (Fin (2 * k + 3)) → PartialWaveSpace k →
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (hJj : IsHilbertSobolevJet (k + 4) J)
    (hV : ∃ V : ℝ → ColumnSpace (Λ.supercell l hl) (spectators M l),
      J [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => V ‖X‖)
    (hJ0 : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r_lift →
      J [] X = oneHoleInnerLiftedProfile E c Z δ k a X)
    (hJn : hilbertJetNormSq J (k + 4) ≤ C_K)
    (hJw : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
      (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
        OneHoleFormDomain (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
          (oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
            (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (J w X))) ∧
      Integrable (fun X => Transport.holeForm E (Transport.cellPoint (Λ.supercell l hl) c)
          (oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
            (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (J w X)))
        (volume : Measure (PartialWaveSpace k)) ∧
      (∫ X : PartialWaveSpace k, Transport.holeForm E (Transport.cellPoint (Λ.supercell l hl) c)
          (oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
            (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (J w X))) ≤ C_F) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let receiver := Transport.cellPoint S c
    let z := oneHoleMaskedTrace E c Z δ k a
    let C_E := |C_F| + C_H * C_K
    let C_K' := C_K + 2 * C₄ * C_K
    ‖z‖ ^ 2 ≤ C_K' ∧ SpectatorFormDomain E receiver z ∧
    |Transport.holeForm E receiver z| ≤
      C_E + C₃ * ((1 + ((2 * k + 3 : ℕ) : ℝ) ^ (k + 3)) * C_E) + C_H * C_K' ∧
    ∃ J : List (Fin (2 * k + 3)) → PartialWaveSpace k → ColumnSpace S n,
      IsHilbertSobolevJet (k + 4) J ∧
      (∃ V : ℝ → ColumnSpace S n,
        J [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => V ‖X‖) ∧
      (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r_lift →
        J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X) ∧
      hilbertRep (J []) 0 = z ∧ hilbertJetNormSq J (k + 4) ≤ C_K' ∧
      ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
        let energy (X : PartialWaveSpace k) :=
          Transport.holeForm E receiver (J w X) + C_H * ‖J w X‖ ^ 2
        (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
          OneHoleFormDomain receiver (δ / (l : ℝ)) (J w X)) ∧
        Integrable energy (volume : Measure (PartialWaveSpace k)) ∧
        (∫ X : PartialWaveSpace k, energy X) ≤
          C_E + C₃ * ((1 + ((2 * k + 3 : ℕ) : ℝ) ^ (k + 3)) * C_E) + C_H * C_K' := by
  intro S n receiver z C_E C_K'
  let b := oneHoleSmoothMask S n receiver (δ / (l : ℝ))
  let T : ColumnSpace S n →L[ℝ] ColumnSpace S n := b.restrictScalars ℝ
  have hTb : ∀ v, T v = b v := fun _ => rfl
  have hT : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, hTb]; exact norm_oneHoleSmoothMask_apply_le S n receiver _ v
  let JM : List (Fin (2 * k + 3)) → PartialWaveSpace k → ColumnSpace S n := fun w X => T (J w X)
  have hJMj : IsHilbertSobolevJet (k + 4) JM := hJj.map_clm T
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hδ_red : 0 < δ / (l : ℝ) := div_pos hδ hl_pos
  have hCK : 0 ≤ C_K := (hilbertJetNormSq_nonneg J (k + 4)).trans hJn
  -- the continuous representative of the inner jet and the trace
  obtain ⟨hGc, hGae, hGb⟩ := hemb₄ (ColumnSpace S n) J hJj
  set G := hilbertRep (J [])
  have hinner : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r_lift →
      oneHoleInnerLiftedProfile E c Z δ k a X = G X := by
    filter_upwards [hJ0, hGae] with X h1 h2 hX
    rw [← h1 hX, h2]
  obtain ⟨-, hz⟩ := oneHoleMaskedTrace_eq_hilbertRep_of_continuousOn E c Z hδ k a
    isOpen_ball (mem_ball_self hr) hGc.continuousOn hinner
  have hzG : z = b (G 0) := hz
  have hrepM : hilbertRep (JM []) = fun X => T (G X) := hilbertRep_map_clm T (J []) hGc hGae
  have hrep0 : hilbertRep (JM []) 0 = z := by rw [hrepM]; exact hzG.symm
  -- norm of the trace
  have hG0 : ‖G 0‖ ^ 2 ≤ 2 * C₄ * C_K := by
    have h := hGb 1 one_pos 0
    simp only [one_pow, one_mul, div_one] at h
    have h0 := hardyJetIntegral_le_hilbertJetNormSq J (Nat.zero_le (k + 4))
    have h4 := hardyJetIntegral_le_hilbertJetNormSq J (le_refl (k + 4))
    exact h.trans (le_of_le_of_eq
      (mul_le_mul_of_nonneg_left (add_le_add (h0.trans hJn) (h4.trans hJn)) hC₄) (by ring))
  have hz2 : ‖z‖ ^ 2 ≤ C_K' := by
    have hzle : ‖z‖ ≤ ‖G 0‖ := by rw [hzG]; exact norm_oneHoleSmoothMask_apply_le S n receiver _ _
    exact ((pow_le_pow_left₀ (norm_nonneg _) hzle 2).trans hG0).trans
      (le_add_of_nonneg_left hCK)
  -- each masked level: form domain, the energy and its integral
  have hdomain : ∀ v : ColumnSpace S n, OneHoleFormDomain receiver (δ / (l : ℝ)) v →
      v ∈ Set.range Q.evaluation := fun v hv => by rw [Q.range_eq]; exact hv
  have hsqM : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 4 →
      Integrable (fun X => ‖JM w X‖ ^ 2) (volume : Measure (PartialWaveSpace k)) := fun w hw =>
    (memLp_two_iff_integrable_sq_norm (hJMj.memLp w hw).aestronglyMeasurable).mp (hJMj.memLp w hw)
  have hsqJ : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 4 →
      Integrable (fun X => ‖J w X‖ ^ 2) (volume : Measure (PartialWaveSpace k)) := fun w hw =>
    (memLp_two_iff_integrable_sq_norm (hJj.memLp w hw).aestronglyMeasurable).mp (hJj.memLp w hw)
  have hlevel : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 4 →
      (∫ X, ‖JM w X‖ ^ 2) ≤ C_K := fun w hw => by
    refine (integral_mono (hsqM w hw) (hsqJ w hw) fun X => ?_).trans
      ((integral_level_le_normSq J w hw).trans hJn)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_oneHoleSmoothMask_apply_le S n receiver _ _) 2
  let energy : List (Fin (2 * k + 3)) → PartialWaveSpace k → ℝ := fun w X =>
    Transport.holeForm E receiver (JM w X) + C_H * ‖JM w X‖ ^ 2
  have henergy : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
      Integrable (energy w) (volume : Measure (PartialWaveSpace k)) ∧
      (∫ X, energy w X) ≤ C_E := fun w hw => by
    have hi1 := (hJw w hw).2.1
    have hi2 := (hsqM w (by omega)).const_mul C_H
    refine ⟨hi1.add hi2, ?_⟩
    change (∫ X, (Transport.holeForm E receiver (b (J w X)) + C_H * ‖JM w X‖ ^ 2)) ≤ _
    rw [integral_add hi1 hi2, integral_const_mul]
    have h1 := (hJw w hw).2.2
    have h2 := mul_le_mul_of_nonneg_left (hlevel w (by omega)) hC_H
    simp only [C_E]
    linarith [le_abs_self C_F]
  have hC_E : 0 ≤ C_E := add_nonneg (abs_nonneg _) (mul_nonneg hC_H hCK)
  -- the realization-valued jet
  let _ : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.rclikeToReal ℂ Q.Carrier
  let _ : MeasurableSpace Q.Carrier := borel Q.Carrier
  have _ : BorelSpace Q.Carrier := ⟨rfl⟩
  let _ : MeasurableSpace (ColumnSpace S n) := borel (ColumnSpace S n)
  have _ : BorelSpace (ColumnSpace S n) := ⟨rfl⟩
  have hinj : Function.Injective Q.evaluation := NormingFormRealization.evaluation_injective Q
  have _ : TopologicalSpace.SeparableSpace Q.Carrier := separableSpace_of_injective _ hinj
  let I : Q.Carrier →L[ℝ] ColumnSpace S n := Q.evaluation.restrictScalars ℝ
  have hIe : ∀ u, I u = Q.evaluation u := fun _ => rfl
  have hI : MeasurableEmbedding I := I.continuous.measurableEmbedding hinj
  have hrange : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
      ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), JM w X ∈ Set.range I := fun w hw => by
    filter_upwards [(hJw w hw).1] with X hX
    exact hdomain _ hX
  have hpre : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
      (fun X => ‖hI.invFun (JM w X)‖ ^ 2) =ᵐ[(volume : Measure (PartialWaveSpace k))]
        energy w := fun w hw => by
    filter_upwards [hrange w hw] with X hX
    obtain ⟨u, hu⟩ := hX
    rw [← hu, hI.leftInverse_invFun u, norm_sq_eq_holeForm E g receiver _ _ Q u]
    change _ = Transport.holeForm E receiver (JM w X) + C_H * ‖JM w X‖ ^ 2
    rw [← hu]
    rfl
  have hint : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
      Integrable (fun X => ‖hI.invFun (JM w X)‖ ^ 2) (volume : Measure (PartialWaveSpace k)) :=
    fun w hw => (henergy w hw).1.congr (hpre w hw).symm
  have hL := hLift (2 * k + 3) (k + 3) Q.Carrier (ColumnSpace S n) I hI JM
    (isHilbertSobolevJet_of_le hJMj (by omega)) hrange hint
  dsimp only at hL
  obtain ⟨hJQ, hIJQ⟩ := hL
  set JQ : List (Fin (2 * k + 3)) → PartialWaveSpace k → Q.Carrier :=
    fun w X => hI.invFun (JM w X)
  -- the trace is the evaluation of the realization-valued representative
  set u := hilbertRep (JQ []) 0
  have htwo := jet_two_norm (2 * k + 3) (k + 3) (by omega) (ColumnSpace S n) Q.Carrier I (JM [])
    JQ hJQ (hIJQ [] (Nat.zero_le _)).symm
  have hevu : Q.evaluation u = z := by
    rw [← hIe, ← hrep0, htwo]
  have hzdom : OneHoleFormDomain receiver (δ / (l : ℝ)) z := by
    have h : Q.evaluation u ∈ Set.range Q.evaluation := Set.mem_range_self u
    rw [Q.range_eq, hevu] at h
    exact h
  -- the realization norm of the trace
  have hQlevel : ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
      (∫ X, ‖JQ w X‖ ^ 2) ≤ C_E := fun w hw => by
    rw [integral_congr_ae (hpre w hw)]
    exact (henergy w hw).2
  have hu : ‖u‖ ^ 2 ≤ C₃ * ((1 + ((2 * k + 3 : ℕ) : ℝ) ^ (k + 3)) * C_E) := by
    obtain ⟨-, -, hb⟩ := hemb₃ Q.Carrier JQ hJQ
    have h := hb 1 one_pos 0
    simp only [one_pow, one_mul, div_one] at h
    have h0 : hardyJetIntegral JQ 0 [] ≤ C_E := by
      simpa [hardyJetIntegral] using hQlevel [] (Nat.zero_le _)
    have h3 : hardyJetIntegral JQ (k + 3) [] ≤ ((2 * k + 3 : ℕ) : ℝ) ^ (k + 3) * C_E :=
      hardyJetIntegral_le_pow JQ hQlevel (k + 3) [] (by simp)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₃)
    linarith
  have hnormu := norm_sq_eq_holeForm E g receiver _ _ Q u
  rw [hevu] at hnormu
  have hhole : |Transport.holeForm E receiver z| ≤
      C_E + C₃ * ((1 + ((2 * k + 3 : ℕ) : ℝ) ^ (k + 3)) * C_E) + C_H * C_K' := by
    have hzK := mul_le_mul_of_nonneg_left hz2 hC_H
    have hzz : 0 ≤ C_H * ‖z‖ ^ 2 := mul_nonneg hC_H (sq_nonneg _)
    have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have hCK'0 : 0 ≤ C_H * C_K' := hzz.trans hzK
    rw [abs_le]
    constructor <;> linarith
  have hQ_nonneg : 0 ≤ C₃ * ((1 + ((2 * k + 3 : ℕ) : ℝ) ^ (k + 3)) * C_E) :=
    mul_nonneg hC₃ (mul_nonneg (by positivity) hC_E)
  have hCK'0 : 0 ≤ C_K' := by simp only [C_K']; positivity
  refine ⟨hz2, OneHoleFormDomain.toSpectatorFormDomain E receiver receiver _ hzdom, hhole,
    JM, hJMj, ?_, ?_, hrep0, ?_, ?_⟩
  · obtain ⟨V, hV⟩ := hV
    exact ⟨fun r => T (V r), hV.mono fun X hX => by simp only [JM, hX]⟩
  · filter_upwards [hJ0] with X h hX
    change T (J [] X) = b (oneHoleLiftedProfile E c Z k a X)
    rw [hTb, h hX]
    unfold oneHoleInnerLiftedProfile
    rw [show δ / (2 * (l : ℝ)) = (δ / (l : ℝ)) / 2 by ring]
    exact oneHoleSmoothMask_comp_inner_oneHoleMask S n receiver hδ_red _
  · refine (hilbertJetNormSq_map_clm_le hJj T).trans ?_
    have hT2 : ‖T‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg T) hT 2
      rwa [one_pow] at this
    have h0 : 0 ≤ hilbertJetNormSq J (k + 4) := hilbertJetNormSq_nonneg J (k + 4)
    have hle : C_K ≤ C_K' := le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hC₄) hCK)
    calc ‖T‖ ^ 2 * hilbertJetNormSq J (k + 4) ≤ 1 * C_K := mul_le_mul hT2 hJn h0 zero_le_one
      _ = C_K := one_mul _
      _ ≤ C_K' := hle
  · intro w hw
    refine ⟨(hJw w hw).1, (henergy w hw).1, ?_⟩
    have := (henergy w hw).2
    have hCH : 0 ≤ C_H * C_K' := mul_nonneg hC_H hCK'0
    change (∫ X, energy w X) ≤ _
    linarith

end Cell

end OneHoleJetTop

open OneHoleJetTop in
/-- The one-hole trace jet from the form realization, the jet lift and the lifted regularity. -/
theorem oneHole_trace_jet_of_lifted_regularity
    (hReal : oneHole_shifted_form_realization_statement)
    (hLift : oneHole_ambient_jet_lift_statement)
    (hLR : oneHole_lifted_regularity_statement) :
    oneHole_trace_jet_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨C_H, L₁, hC_H, hQ⟩ := hReal M c δ hδ
  obtain ⟨r_lift, C_K, C_F, L₂, hr, hrρ, hCK, hJ⟩ := hLR M c ρ_c Z δ hc hδ k
  obtain ⟨C₃, hC₃, hemb₃⟩ := jet_embedding (2 * k + 3) (k + 3) (by omega)
  obtain ⟨C₄, hC₄, hemb₄⟩ := jet_embedding (2 * k + 3) (k + 4) (by omega)
  let C_E := |C_F| + C_H * C_K
  let C_K' := C_K + 2 * C₄ * C_K
  have hC_E : 0 ≤ C_E := add_nonneg (abs_nonneg _) (mul_nonneg hC_H hCK)
  have hCK' : 0 ≤ C_K' := by positivity
  refine ⟨r_lift, C_K', C_E + C₃ * ((1 + ((2 * k + 3 : ℕ) : ℝ) ^ (k + 3)) * C_E) + C_H * C_K',
    C_H, max L₁ L₂, hr, hrρ, hCK', by positivity, hC_H, ?_⟩
  intro l hl hL E a
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  obtain ⟨Q⟩ := hQ l hl (le_of_max_le_left hL) E g C_H le_rfl
  obtain ⟨J, hJj, hV, hJ0, hJn, hJw⟩ := hJ l hl (le_of_max_le_right hL) E a
  exact cell_of_lifted E c Z δ hδ k a hr hC_H hC₃ hC₄ (fun H _ _ _ _ _ J hJ => hemb₃ H J hJ)
    (fun H _ _ _ _ _ J hJ => hemb₄ H J hJ) hLift g Q J hJj hV hJ0 hJn hJw

end ThermalCrystals.Ground
