module

public import ThermalCrystals.Ground.AveragedRotationRecentre

/-! # Fubini theorem for the centre average

The centre average of the increment of a potential, with the order of integration exchanged. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation

open Transport

private theorem integrable_comp_centre_iff (g : Phys → ℝ) (x : Phys) (ω : RotationGroup)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun z => g (x - ℓ • rotationAction ω z)) ↔ Integrable g := by
  let R := rotationAction ω
  have hRot := R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding
    (g := fun y : Phys => g (x - ℓ • y))
  have hShift := (measurePreserving_add_left (volume : Measure Phys) x).integrable_comp_emb
    (Homeomorph.addLeft x).measurableEmbedding (g := g)
  refine hRot.trans ?_
  simp_rw [sub_eq_add_neg, ← neg_smul]
  exact (integrable_comp_smul_iff volume (fun y : Phys => g (x + y)) (neg_ne_zero.mpr hℓ.ne')).trans hShift

set_option maxHeartbeats 850000 in
/-- For a fixed orientation, integrability in the pair of relative position and point is
integrability in the pair of centre and point, and the two iterated integrals agree up to the
Jacobian `ℓ ^ 3`. -/
theorem compactTwistAt_centre_fubini {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (f : Phys → ℝ)
    (hf : ∀ z ∉ ball (0 : Phys) 1, f z = 0)
    (ψ ρ U : Phys → ℝ) (hψ : Measurable ψ) (hρ : Measurable ρ) (hU : Measurable U)
    (hd : Measurable (twistDisplacement ℓ t f)) (ω : RotationGroup)
    (hMoving : Integrable (fun p : Phys × Phys =>
      (ψ (p.2 - ℓ • rotationAction ω p.1) * ρ p.2) *
        rotationIncrement U (rotationAction ω (twistDisplacement ℓ t f p.1)) p.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod volume)) :
    (∫ z in ball (0 : Phys) 1, ∫ x, (ψ (x - ℓ • rotationAction ω z) * ρ x) *
      rotationIncrement U (rotationAction ω (twistDisplacement ℓ t f z)) x) =
      (ℓ ^ 3)⁻¹ * (∫ a, ψ a * ∫ x, ρ x * (U (compactTwistAt ℓ t f a ω x) - U x)) ∧
    Integrable (fun a => ψ a * ∫ x, ρ x * (U (compactTwistAt ℓ t f a ω x) - U x)) := by
  let Z := ball (0 : Phys) 1
  let μ := (volume : Measure Phys).restrict Z
  let g (a x : Phys) := ψ a * ρ x * (U (compactTwistAt ℓ t f a ω x) - U x)
  let m (z x : Phys) := (ψ (x - ℓ • rotationAction ω z) * ρ x) *
    rotationIncrement U (rotationAction ω (twistDisplacement ℓ t f z)) x
  have hRe (x z : Phys) : m z x = g (x - ℓ • rotationAction ω z) x := by
    dsimp only [m, g, rotationIncrement]
    rw [compactTwistAt_recentre hℓ]
  have hZero (x z : Phys) (hz : z ∉ Z) : m z x = 0 := by
    dsimp only [m]
    rw [twistDisplacement_zero_of_profile_eq_zero ℓ t f z (hf z hz)]
    simp [rotationIncrement]
  have hIndicator (x : Phys) : Z.indicator (fun z => m z x) = fun z => m z x := by
    funext z
    by_cases hz : z ∈ Z
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, hZero x z hz]
  have hMeasShift : Measurable (fun p : Phys × Phys =>
      ℓ⁻¹ • (rotationAction ω).symm (p.1 - p.2)) :=
    (((rotationAction ω).symm.continuous.measurable).comp
      (measurable_fst.sub measurable_snd)).const_smul ℓ⁻¹
  have hMap : Measurable (fun p : Phys × Phys => compactTwistAt ℓ t f p.2 ω p.1) :=
    measurable_fst.add ((rotationAction ω).continuous.measurable.comp (hd.comp hMeasShift))
  have hG : Measurable (Function.uncurry fun x a => g a x) :=
    ((hψ.comp measurable_snd).mul (hρ.comp measurable_fst)).mul
      ((hU.comp hMap).sub (hU.comp measurable_fst))
  have hSigned (x : Phys) : (∫ z, m z x ∂μ) = (ℓ ^ 3)⁻¹ * ∫ a, g a x := by
    rw [← integral_indicator (show MeasurableSet Z from measurableSet_ball), hIndicator x]
    simp_rw [hRe x]
    exact centre_integral_change (fun a => g a x) x ω hℓ
  have hAbs (x : Phys) : (∫ z, ‖m z x‖ ∂μ) = (ℓ ^ 3)⁻¹ * ∫ a, ‖g a x‖ := by
    rw [← integral_indicator (show MeasurableSet Z from measurableSet_ball)]
    have he : Z.indicator (fun z => ‖m z x‖) = fun z => ‖m z x‖ := by
      funext z
      by_cases hz : z ∈ Z
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz, hZero x z hz, norm_zero]
    rw [he]
    simp_rw [hRe x]
    exact centre_integral_change (fun a => ‖g a x‖) x ω hℓ
  have hM : Integrable (Function.uncurry m) (μ.prod volume) := hMoving
  have hGInt : Integrable (Function.uncurry fun x a => g a x) (volume.prod volume) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).2
    constructor
    · filter_upwards [hM.prod_left_ae] with x hx
      have hI := (integrable_indicator_iff (show MeasurableSet Z from measurableSet_ball)).2 hx
      change Integrable (Z.indicator (fun z => m z x)) at hI
      rw [hIndicator x] at hI
      exact (integrable_comp_centre_iff (fun a => g a x) x ω hℓ).1
        (hI.congr (ae_of_all _ (hRe x)))
    · have hI := hM.swap.integral_norm_prod_left
      change Integrable (fun x => ∫ z, ‖m z x‖ ∂μ) at hI
      simp_rw [hAbs] at hI
      exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
        (inv_ne_zero (pow_ne_zero _ hℓ.ne'))) _).mp hI
  have hFactor (a : Phys) : (∫ x, g a x) =
      ψ a * ∫ x, ρ x * (U (compactTwistAt ℓ t f a ω x) - U x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp [g]; ring)
  refine ⟨?_, hGInt.integral_prod_right.congr (ae_of_all _ hFactor)⟩
  calc
    _ = ∫ x, ∫ z, m z x ∂μ := integral_integral_swap hM
    _ = (ℓ ^ 3)⁻¹ * ∫ x, ∫ a, g a x := by simp_rw [hSigned, integral_const_mul]
    _ = _ := by simp_rw [integral_integral_swap hGInt, hFactor]

set_option maxHeartbeats 900000 in
/-- A bound on the increment for every centre and orientation gives the averaged bound with the
power `D ^ (14 / 5)`. -/
theorem compactTwist_average_le_of_centre_bound {D t P Q : ℝ}
    (hD : 1 ≤ D) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (f ψ ρ U : Phys → ℝ) (hf : ∀ z ∉ ball (0 : Phys) 1, f z = 0)
    (hψ : Measurable ψ) (hρ : Measurable ρ) (hU : Measurable U)
    (hψ₀ : ∀ a, 0 ≤ ψ a) (hψInt : Integrable ψ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hMass : (∫ a, ψ a) ≤ Cψ * D ^ 3) :
    let ℓ := D ^ (4 / 5 : ℝ)
    Measurable (twistDisplacement ℓ t f) →
    Integrable (fun p : Phys × (RotationGroup × Phys) =>
      (ψ (p.2.2 - ℓ • rotationAction p.2.1 p.1) * ρ p.2.2) *
        rotationIncrement U (rotationAction p.2.1 (twistDisplacement ℓ t f p.1)) p.2.2)
      ((volume.restrict (ball (0 : Phys) 1)).prod (rotationHaar.prod volume)) →
    (∀ ω a, ψ a ≠ 0 → (∫ x, ρ x * (U (compactTwistAt ℓ t f a ω x) - U x)) ≤
      P + Q * (t / ℓ) * D ^ 3) →
    (∫ z in ball (0 : Phys) 1, ∫ ω, (∫ x, (ψ (x - ℓ • rotationAction ω z) * ρ x) *
      rotationIncrement U (rotationAction ω (twistDisplacement ℓ t f z)) x) ∂rotationHaar) ≤
      Cψ * (P + Q) * D ^ (14 / 5 : ℝ) := by
  intro ℓ hd hMoving hCentre
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hD) _
  let μ := (volume : Measure Phys).restrict (ball (0 : Phys) 1)
  let m (z : Phys) (ω : RotationGroup) (x : Phys) :=
    (ψ (x - ℓ • rotationAction ω z) * ρ x) *
      rotationIncrement U (rotationAction ω (twistDisplacement ℓ t f z)) x
  let V := (volume : Measure Phys)
  have hAssoc : Integrable (fun p : (Phys × RotationGroup) × Phys => m p.1.1 p.1.2 p.2)
      ((μ.prod rotationHaar).prod V) :=
    (measurePreserving_prodAssoc μ rotationHaar V).integrable_comp_of_integrable hMoving
  have hSwapMap : MeasurePreserving (Prod.swap : RotationGroup × Phys → Phys × RotationGroup)
      (rotationHaar.prod μ) (μ.prod rotationHaar) :=
    Measure.measurePreserving_swap
  have hSwapAssoc : Integrable (fun p : (RotationGroup × Phys) × Phys => m p.1.2 p.1.1 p.2)
      ((rotationHaar.prod μ).prod V) :=
    (hSwapMap.prod (MeasurePreserving.id V)).integrable_comp_of_integrable hAssoc
  have hSwap : Integrable (fun p : RotationGroup × (Phys × Phys) => m p.2.1 p.1 p.2.2)
      (rotationHaar.prod (μ.prod V)) :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc rotationHaar μ V)).integrable_comp_of_integrable hSwapAssoc
  have hZ : Integrable (fun p : Phys × RotationGroup => ∫ x, m p.1 p.2 x) (μ.prod rotationHaar) :=
    hAssoc.integral_prod_left
  have hHaar : Integrable (fun ω => ∫ z, (∫ x, m z ω x) ∂μ) rotationHaar :=
    hZ.integral_prod_right
  let W := P + Q * (t / ℓ) * D ^ 3
  let Bound := (ℓ ^ 3)⁻¹ * (Cψ * D ^ 3 * W)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hEach : ∀ᵐ ω ∂rotationHaar, (∫ z, (∫ x, m z ω x) ∂μ) ≤ Bound := by
    filter_upwards [hSwap.prod_right_ae] with ω hω
    obtain ⟨he, hInt⟩ := compactTwistAt_centre_fubini hℓ t f hf ψ ρ U hψ hρ hU hd ω hω
    change (∫ z, (∫ x, m z ω x) ∂μ) = _ at he
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ ∫ a, ψ a * W := by
        apply integral_mono_ae hInt (hψInt.mul_const W)
        refine ae_of_all _ fun a => ?_
        by_cases ha : ψ a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (hCentre ω a ha) (hψ₀ a)
      _ ≤ _ := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right hMass hW
  have hScale : Bound ≤ Cψ * (P + Q) * D ^ (14 / 5 : ℝ) := by
    have hs := compactTwist_variational_scale hD ht₁ hP hQ
    have hEq : Bound = Cψ * ((D / ℓ) ^ 3 * W) := by
      dsimp only [Bound]
      rw [div_pow, div_eq_mul_inv]
      ring
    rw [hEq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hCψ
  change (∫ z, (∫ ω, (∫ x, m z ω x) ∂rotationHaar) ∂μ) ≤ _
  rw [integral_integral_swap hZ]
  refine (integral_mono_ae hHaar (integrable_const Bound) hEach).trans ?_
  simpa [integral_const, Measure.real] using hScale

end ThermalCrystals.Ground.AveragedRotation
