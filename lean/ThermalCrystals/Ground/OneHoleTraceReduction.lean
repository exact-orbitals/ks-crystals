module

public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.Ground.SobolevTraceRadial
public import ThermalCrystals.Ground.RadialTransfer
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # Column-norm bounds for the one-hole harmonic trace -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator

theorem stronglyMeasurable_oneHoleRadialMoment {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (k : ℕ) (a : Fin (2 * k + 1)) :
    StronglyMeasurable (oneHoleRadialMoment E c k a) :=
  stronglyMeasurable_angCoeff ⟨k, a⟩
    (E.column_stronglyMeasurable.comp_measurable
      ((measurable_greenProjection _).comp (measurable_const_add c)))

theorem ae_radial_eq_on_Ioc {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f g : ℝ → H} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) {r t₀ : ℝ}
    (ht₀ : t₀ < r)
    (h : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), ‖X‖ < r → f ‖X‖ = g ‖X‖) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 t₀ → f t = g t := by
  let A : Set ℝ := {t | r ≤ t} ∪ {t | f t = g t}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_id).union (hf.measurableSet_eq_fun hg)
  have ha := ae_of_ae_norm (volume : Measure (MixedSobolev.PartialWaveSpace k)) hA
    (h.mono fun X hX => by
      by_cases hx : r ≤ ‖X‖
      · exact Or.inl hx
      · exact Or.inr (hX (lt_of_not_ge hx)))
  rw [ae_restrict_iff' measurableSet_Ioi] at ha
  filter_upwards [ha] with t ht hI
  rcases ht hI.1 with hfar | heq
  · exact ((hI.2.trans_lt ht₀).not_ge hfar).elim
  · exact heq

/-- A uniform ambient column jet implies the lifted representative bound and the radial column-norm
asymptotics. -/
theorem oneHole_column_trace_of_radial_jet (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
        (E : GroundCell M l hl) (c : Phys) {Z δ : ℝ}
        (_hZ : 0 ≤ Z) (_hδ : 0 < δ) (a : Fin (2 * k + 1))
        (J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k →
          ColumnSpace (Λ.supercell l hl) (spectators M l))
        (r t₀ K : ℝ) (_ht₀ : t₀ < r),
        IsHilbertSobolevJet (k + 4) J →
        (∃ V : ℝ → ColumnSpace (Λ.supercell l hl) (spectators M l),
          J [] =ᵐ[(volume : Measure (MixedSobolev.PartialWaveSpace k))] fun X => V ‖X‖) →
        (∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), X ∈ ball (0 : MixedSobolev.PartialWaveSpace k) r →
          J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X) →
        hilbertRep (J []) 0 = oneHoleMaskedTrace E c Z δ k a →
        hilbertJetNormSq J (k + 4) ≤ K →
        let S := Λ.supercell l hl
        let n := spectators M l
        let κ := twoHoleKappa Z k
        let z := oneHoleMaskedTrace E c Z δ k a
        let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
        let b_sharp := oneHoleMask S n (reducePosition S c) (2 * (δ / (l : ℝ)))
        let C := Real.sqrt (A * K)
        (∀ X ∈ closedBall (0 : MixedSobolev.PartialWaveSpace k) t₀,
          ‖hilbertRep (oneHoleMaskedLiftedProfile E c Z δ k a) X - z‖ ≤
            C * ‖X‖ ^ (3 / 2 : ℝ)) ∧
        (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 t₀ →
          ‖((t ^ k)⁻¹ * Real.exp (κ * t)) • b (oneHoleRadialMoment E c k a t) - z‖ ≤
            C * t ^ (3 / 2 : ℝ) ∧
          ‖b (oneHoleRadialMoment E c k a t) - (t ^ k * Real.exp (-κ * t)) • z‖ ≤
            C * t ^ ((k : ℝ) + 3 / 2) ∧
          ‖b_sharp (oneHoleRadialMoment E c k a t) -
              (t ^ k * Real.exp (-κ * t)) • b_sharp z‖ ≤
            C * t ^ ((k : ℝ) + 3 / 2)) := by
  obtain ⟨A, hA, hEven⟩ := jet_even.{0} (2 * k + 3) (k + 3) (by omega)
  refine ⟨A, hA, ?_⟩
  intro Λ M l hl E c Z δ hZ hδ a J r t₀ K ht₀ hJ hRadial hProfile hZero hK
  dsimp only
  let S := Λ.supercell l hl
  let n := spectators M l
  let κ := twoHoleKappa Z k
  let z := oneHoleMaskedTrace E c Z δ k a
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  let b_sharp := oneHoleMask S n (reducePosition S c) (2 * (δ / (l : ℝ)))
  let C := Real.sqrt (A * K)
  let H := ColumnSpace S n
  let rep := hilbertRep (J [])
  let F (t : ℝ) : H := ((t ^ k)⁻¹ * Real.exp (κ * t)) • b (oneHoleRadialMoment E c k a t)
  have hShort : IsHilbertSobolevJet (k + 3) J := by
    simpa only [List.append_nil] using hJ.from_component (i := k + 3) [] (by simp)
  have hNorm : hilbertJetNormSq J (k + 3) ≤ K := by
    calc
      hilbertJetNormSq J (k + 3) ≤ hilbertJetNormSq J (k + 4) := by
        unfold hilbertJetNormSq
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        intro i _ _
        exact hardyJetIntegral_nonneg J i []
      _ ≤ K := hK
  have hK0 : 0 ≤ K := (hilbertJetNormSq_nonneg J (k + 4)).trans hK
  have hAK : 0 ≤ A * K := mul_nonneg hA hK0
  have hTaylor (X : MixedSobolev.PartialWaveSpace k) : ‖rep X - z‖ ≤ C * ‖X‖ ^ (3 / 2 : ℝ) := by
    have hSq := (hEven H J hShort (even_of_radial hRadial)).2 X
    have hRpow : (‖X‖ ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = ‖X‖ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg X),
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hAK, hRpow]
    change ‖hilbertRep (J []) X - oneHoleMaskedTrace E c Z δ k a‖ ^ 2 ≤ _
    rw [← hZero]
    calc
      _ ≤ A * ‖X‖ ^ 3 * hilbertJetNormSq J (k + 3) := hSq
      _ ≤ A * ‖X‖ ^ 3 * K :=
        mul_le_mul_of_nonneg_left hNorm (mul_nonneg hA (pow_nonneg (norm_nonneg X) 3))
      _ = A * K * ‖X‖ ^ 3 := by ring
  have ⟨hContinuous, hRep⟩ :=
    sobolevEmbed_continuous_ae hShort (show 2 * k + 3 < 2 * (k + 3) by omega)
  have hLocal : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), X ∈ ball 0 r →
      oneHoleMaskedLiftedProfile E c Z δ k a X = rep X := by
    filter_upwards [hRep, hProfile] with X hX hP hBall
    exact (hP hBall).symm.trans hX.symm
  have hAgreement := hilbertRep_eqOn_of_continuousOn isOpen_ball hContinuous.continuousOn hLocal
  refine ⟨fun X hX => ?_, ?_⟩
  · rw [hAgreement (closedBall_subset_ball ht₀ hX)]
    exact hTaylor X
  let e₀ : MixedSobolev.PartialWaveSpace k := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hRadius (t : ℝ) (ht : 0 ≤ t) : ‖t • e₀‖ = t := by
    simp [norm_smul, he₀, Real.norm_of_nonneg ht]
  have hRepRadial := jet_radial (2 * k + 3) (k + 3) (by omega) H J hShort hRadial
  have hF : StronglyMeasurable F :=
    ((measurable_id.pow_const k).inv.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).stronglyMeasurable.smul
      (b.continuous.comp_stronglyMeasurable (stronglyMeasurable_oneHoleRadialMoment E c k a))
  have hG : Continuous fun t : ℝ => rep (t • e₀) :=
    hContinuous.comp (continuous_id.smul continuous_const)
  have hEq : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), ‖X‖ < r →
      F ‖X‖ = rep (‖X‖ • e₀) := by
    filter_upwards [hLocal] with X hX hr
    have hIdentity : F ‖X‖ = oneHoleMaskedLiftedProfile E c Z δ k a X := by
      simp only [F, oneHoleMaskedLiftedProfile, oneHoleLiftedProfile, κ, b, S, n, ContinuousLinearMap.map_smul_of_tower]
      rw [mul_comm]
    exact hIdentity.trans ((hX (mem_ball_zero_iff.mpr hr)).trans
      (hRepRadial X _ (hRadius ‖X‖ (norm_nonneg X)).symm))
  have hAe := ae_radial_eq_on_Ioc hF hG.stronglyMeasurable ht₀ hEq
  have hδ_red : 0 < δ / (l : ℝ) := div_pos hδ (by exact_mod_cast (show 0 < l by omega))
  filter_upwards [hAe] with t hEt hI
  have ht : 0 < t := hI.1
  have hGauged : ‖F t - z‖ ≤ C * t ^ (3 / 2 : ℝ) := by
    rw [hEt hI]
    simpa only [hRadius t ht.le] using hTaylor (t • e₀)
  let m := t ^ k * Real.exp (-κ * t)
  have hM : 0 ≤ m := mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le
  have hCancel : m * ((t ^ k)⁻¹ * Real.exp (κ * t)) = 1 := by
    dsimp only [m]
    rw [show -κ * t = -(κ * t) by ring, Real.exp_neg]
    field_simp [(pow_pos ht k).ne', (Real.exp_pos (κ * t)).ne']
  have hFactor : b (oneHoleRadialMoment E c k a t) - m • z = m • (F t - z) := by
    dsimp only [F]
    rw [smul_sub, smul_smul, hCancel, one_smul]
  have hExp : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (oneHoleCuspRate_nonneg hZ k)) ht.le)
  have hMass : m ≤ t ^ k := mul_le_of_le_one_right (pow_nonneg ht.le _) hExp
  have hPower : t ^ k * t ^ (3 / 2 : ℝ) = t ^ ((k : ℝ) + 3 / 2) := by
    rw [Real.rpow_add ht, Real.rpow_natCast]
  have hSmooth : ‖b (oneHoleRadialMoment E c k a t) - m • z‖ ≤
      C * t ^ ((k : ℝ) + 3 / 2) := by
    rw [hFactor, norm_smul, Real.norm_of_nonneg hM, ← hPower]
    calc
      m * ‖F t - z‖ ≤ m * (C * t ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hGauged hM
      _ ≤ t ^ k * (C * t ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hMass (by positivity)
      _ = C * (t ^ k * t ^ (3 / 2 : ℝ)) := by ring

  refine ⟨hGauged, hSmooth, ?_⟩
  have hMap : b_sharp (b (oneHoleRadialMoment E c k a t) - m • z) =
      b_sharp (oneHoleRadialMoment E c k a t) - m • b_sharp z := by
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
    congr 1
    exact oneHoleMask_two_comp_oneHoleSmoothMask S n _ hδ_red _
  change ‖b_sharp (oneHoleRadialMoment E c k a t) - m • b_sharp z‖ ≤ _
  rw [← hMap]
  calc
    ‖b_sharp (b (oneHoleRadialMoment E c k a t) - m • z)‖ ≤
        ‖b_sharp‖ * ‖b (oneHoleRadialMoment E c k a t) - m • z‖ := b_sharp.le_opNorm _
    _ ≤ 1 * (C * t ^ ((k : ℝ) + 3 / 2)) :=
      mul_le_mul (norm_oneHoleMask_le S n _ _) hSmooth (norm_nonneg _) zero_le_one
    _ = C * t ^ ((k : ℝ) + 3 / 2) := one_mul _

end ThermalCrystals.Ground
