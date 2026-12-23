module

public import ThermalCrystals.Ground.OneTagSystem
public import ThermalCrystals.Ground.ModeRegularity
public import ThermalCrystals.Ground.LiftedMode

/-! # The jets of the lifted modes of a one-tag column

A one-tag column written as a two-tag column does not depend on the position of the second tag near
the origin. The mean over a ball of that position takes the lifted modes of the two-tag column to
jets of the radial lifts of the one-tag column (`exists_one_tag_jet`). -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity ThermalCrystals.Ground.LiftRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground

private theorem plateau_value {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {x e t : ℝ}
    {u v w : K} (value : u = x • t • v) (one : x = 1) (coeff : v = e • w) : u = e • t • w := by
  rw [value, one, one_smul, coeff, smul_comm]

section Mean

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

/-- The normalized indicator function of a ball. -/
private def ballWeight (r : ℝ) : Lp ℝ 2 (volume : Measure Phys) :=
  indicatorConstLp 2 (measurableSet_ball (x := (0 : Phys)) (ε := r)) measure_ball_lt_top.ne
    (volume.real (ball (0 : Phys) r))⁻¹

private theorem ballWeight_ae (r : ℝ) : ballWeight r =ᵐ[volume]
    (ball (0 : Phys) r).indicator fun _ => (volume.real (ball (0 : Phys) r))⁻¹ :=
  indicatorConstLp_coeFn

/-- The mean of a square integrable function over a ball. -/
private def ballMean (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    (r : ℝ) : Lp K 2 (volume : Measure Phys) →L[ℝ] K :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] K →L[ℝ] K).lpPairing volume 2 2 (ballWeight r)

private theorem ballMean_apply (r : ℝ) (g : Lp K 2 (volume : Measure Phys)) :
    ballMean K r g = ⨍ y in ball (0 : Phys) r, g y := by
  rw [ballMean, ContinuousLinearMap.lpPairing_eq_integral, setAverage_eq, ← integral_smul,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae ((ballWeight_ae r).mono fun y hy => ?_)
  change ballWeight r y • g y = _
  rw [hy]
  by_cases h : y ∈ ball (0 : Phys) r
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_smul]

private theorem mean_eq {r : ℝ} (hr : 0 < r) {f : Phys → K} {v : K}
    (h : ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r → f y = v) :
    ⨍ y in ball (0 : Phys) r, f y = v :=
  (setAverage_congr_fun measurableSet_ball h).trans
    (setAverage_const (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne v)

private theorem norm_ballMean_le (r : ℝ) : ‖ballMean K r‖ ≤ ‖ballWeight r‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  have integral : ballMean K r g = L1.integral ((ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] K →L[ℝ] K).holder 1 (ballWeight r) g) := by
    simp [ballMean, ContinuousLinearMap.lpPairing, ← L1.integral_eq']
  rw [integral]
  refine (L1.norm_integral_le _).trans
    ((ContinuousLinearMap.norm_holder_apply_apply_le _ _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := K))) (norm_nonneg _)

end Mean

section Slice

variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private theorem ballMean_slice (r : ℝ) {f : EuclideanSpace ℝ (Fin n) × Phys → K}
    (hf : MemLp f 2 volume) : ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ballMean K r (mixedSlice f X) = ⨍ y in ball (0 : Phys) r, f (X, y) := by
  filter_upwards [ae_memLp_mixedSlice hf] with X hX
  rw [ballMean_apply]
  exact setAverage_congr_fun measurableSet_ball ((coeFn_mixedSlice hX).mono fun y hy _ => hy)

/-- The mean of a mixed jet over a ball of the second variable is a jet in the first. -/
private theorem mean_jet (r : ℝ) {a b : ℕ} {B : ℝ}
    {J : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → K}
    (hJ : IsMixedSobolevJet a b J) (bound : mixedJetNormSq J a b ≤ B ^ 2) :
    IsHilbertSobolevJet a (fun w X => ballMean K r (mixedSlice (J w []) X)) ∧
      hilbertJetNormSq (fun w X => ballMean K r (mixedSlice (J w []) X)) a ≤
        (‖ballWeight r‖ * B) ^ 2 := by
  have slice := (mixed_curry J hJ [] (Nat.zero_le _)).1
  refine ⟨slice.map_clm (ballMean K r), (hilbertJetNormSq_map_clm_le slice (ballMean K r)).trans ?_⟩
  rw [hilbertJetNormSq_mixedSlice J hJ [] (Nat.zero_le _), mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_ballMean_le r) 2) (le_trans ?_ bound)
    (Finset.sum_nonneg fun k _ => mixedJetIntegral_nonneg J k 0 [] []) (sq_nonneg _)
  exact Finset.sum_le_sum fun k _ => Finset.single_le_sum
    (f := fun l => mixedJetIntegral J k l [] []) (fun l _ => mixedJetIntegral_nonneg J k l [] [])
    (Finset.mem_range.mpr (Nat.succ_pos b))

private theorem mean_map {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℝ K']
    [CompleteSpace K'] (r : ℝ) (I : K →L[ℝ] K') {f : EuclideanSpace ℝ (Fin n) × Phys → K}
    {g : EuclideanSpace ℝ (Fin n) × Phys → K'} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (same : (fun z => I (f z)) =ᵐ[volume] g) : ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      I (ballMean K r (mixedSlice f X)) = ballMean K' r (mixedSlice g X) := by
  have same' : ∀ᵐ z ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
      (volume : Measure Phys)), I (f z) = g z := same
  filter_upwards [ballMean_slice r hf, ballMean_slice r hg, ae_memLp_mixedSlice hf,
    Measure.ae_ae_of_ae_prod same'] with X h₁ h₂ h₃ h₄
  have : IsFiniteMeasure (volume.restrict (ball (0 : Phys) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  rw [h₁, h₂, setAverage_eq, setAverage_eq, map_smul,
    ← I.integral_comp_comm ((h₃.restrict _).integrable one_le_two)]
  exact congrArg _ (integral_congr_ae (ae_restrict_of_ae h₄))

end Slice

attribute [local instance] InnerProductSpace.complexToReal

/-- `J` is a jet of the lift of one angular coefficient of `T U` in the cusp gauge, and `V` a jet
with the image `J` under `I`. An operator that fixes the image of `T` fixes `J`. -/
structure OneTagJet {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (I : F →L[ℝ] H) (T : H →L[ℝ] H)
    (U : Phys → H) (Z : ℝ) {d : ℕ} (a : Fin (2 * d + 1)) (r A : ℝ)
    (J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → H)
    (V : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → F) : Prop where
  jet : IsHilbertSobolevJet (d + 4) J
  bound : hilbertJetNormSq J (d + 4) ≤ A ^ 2
  form : IsHilbertSobolevJet (d + 3) V
  form_bound : hilbertJetNormSq V (d + 3) ≤ A ^ 2
  image : ∀ w, w.length ≤ d + 3 → ∀ᵐ X, I (V w X) = J w X
  radial : ∃ R : ℝ → H, J [] =ᵐ[volume] fun X => R ‖X‖
  value : ∀ᵐ X, X ∈ ball 0 r → J [] X =
    Real.exp (Z / (d + 1) * ‖X‖) • (‖X‖⁻¹ ^ d) • angCoeff ⟨d, a⟩ (fun x => T (U x)) ‖X‖
  fixed : ∀ A : H →L[ℝ] H, (∀ v, A (T v) = T v) → ∀ w, w.length ≤ d + 4 →
    ∀ᵐ X, A (J w X) = J w X

/-- The coefficients of a mode of the two-tag column are those of the one-tag column. -/
private theorem mode_coeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (T : H →L[ℝ] H) {P : Phys → H} {ρ : ℝ}
    (v : Column 6 H) (read : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ ρ →
      T (v z) = P (tagX z)) (d : ℕ) (a : Fin (2 * d + 1)) (Z : ℝ) :
    ∀ᵐ p ∂radiusMeasure, p.1 < ρ → ‖p.2‖ < ρ →
      angCoeff ⟨d, a⟩ (tagSliceAt ((tagBall ρ ρ).indicator (modeColumn T d Z v)) p.2) p.1 =
        Real.exp (Z / (d + 1) * p.1) • angCoeff ⟨d, a⟩ P p.1 := by
  filter_upwards [radius_pos, sphere_integrable v, ae_spheres read,
    modeColumn_coeff (ρ := ρ) T d a Z v (h := fun p => v (jointTagCoords.symm p))
      (.of_forall fun z _ => by rw [jointTagCoords.symm_apply_apply])]
    with p pos int same coeff h₁ h₂
  rw [angCoeff_indicator pos h₁ h₂, coeff h₁ h₂]
  refine congrArg _ ((angCoeff_map T int).symm.trans (angCoeff_congr_sphere (same.mono
    fun ω h => ?_)))
  refine (h (sphere_punctured pos h₁ h₂ ω).1).trans ?_
  rw [tagX_jointTagCoords_symm]

/-- The means of the lifts of one coefficient of a two-tag function `f` which has, near the tags,
the coefficients of a function of the first tag. -/
private theorem mean_lifts {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}
    {T : H →L[ℝ] H} {U : Phys → H} {Z r₀ r₁ B C : ℝ} {d : ℕ} {a : Fin (2 * d + 1)}
    {χ : ℝ × Phys → ℝ} {f G : Euclid 6 → H}
    {L W : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
    {V : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F} (hr₀ : 0 < r₀)
    (hr : r₀ ≤ r₁) (one : ∀ t y, 0 ≤ t → t < r₀ → y ∈ ball (0 : Phys) r₀ → χ (t, y) = 1)
    (h : ModeLifts I a χ r₀ r₁ (d + 2) C f G L W V) (square : SquareBound (tagBall r₁ r₁) B f)
    (coeff : ∀ᵐ p ∂radiusMeasure, p.1 < r₁ → ‖p.2‖ < r₁ →
      angCoeff ⟨d, a⟩ (tagSliceAt ((tagBall r₁ r₁).indicator f) p.2) p.1 =
        Real.exp (Z / (d + 1) * p.1) • angCoeff ⟨d, a⟩ (fun x => T (U x)) p.1)
    (fixed : ∀ A : H →L[ℝ] H, (∀ v, A (T v) = T v) → ∀ z, A (f z) = f z) :
    OneTagJet I T U Z a r₀ (‖ballWeight r₀‖ * C) (fun w X => ballMean H r₀ (mixedSlice (L w []) X))
      (fun w X => ballMean F r₀ (mixedSlice (V w []) X)) := by
  have first := mean_jet r₀ h.first h.first_bound
  have form := mean_jet r₀ h.form h.form_bound
  have mem := h.first.memLp [] [] (Nat.zero_le _) (Nat.zero_le _)
  have value := Measure.ae_ae_of_ae_prod h.value
  refine ⟨first.1, first.2, form.1, form.2, fun w hw => mean_map r₀ I
    (h.form.memLp w [] hw (Nat.zero_le _)) (h.first.memLp w [] (hw.trans (Nat.le_succ _))
      (Nat.zero_le _)) (h.image w [] hw (Nat.zero_le _)), ⟨fun t => ⨍ y in ball (0 : Phys) r₀,
        χ (t, y) • (t⁻¹ ^ d) • angCoeff ⟨d, a⟩ (tagSliceAt ((tagBall r₁ r₁).indicator f) y) t, ?_⟩,
    ?_, fun A hA w hw => ?_⟩
  · filter_upwards [ballMean_slice r₀ mem, value] with X h₁ h₂
    rw [h₁]
    exact setAverage_congr_fun measurableSet_ball (h₂.mono fun y hy _ => hy)
  · filter_upwards [ballMean_slice r₀ mem, value, Measure.ae_ae_of_ae_prod (ae_lift d coeff)]
      with X h₁ h₂ h₃ hX
    have hX' := mem_ball_zero_iff.mp hX
    rw [h₁]
    refine mean_eq hr₀ ?_
    filter_upwards [h₂, h₃] with y h₂ h₃ hy
    exact plateau_value h₂ (one _ _ (norm_nonneg _) hX' hy) (h₃ (hX'.trans_le hr)
      ((mem_ball_zero_iff.mp hy).trans_le hr))
  · have mem' := h.first.memLp w [] hw (Nat.zero_le _)
    refine mean_map r₀ A mem' mem' (h.first.map_ae A h.first ?_ w [] hw (Nat.zero_le _))
    filter_upwards [h.value, ae_lift d (angCoeff_indicator_map (isOpen_tagBall r₁ r₁).measurableSet
      (I := A) square (.of_forall fun z _ => fixed A hA z) ⟨d, a⟩)] with z h₁ h₂
    rw [h₁, map_smul, map_smul, h₂]

/-- One constant for the lifts of all coefficients of degree `d`. -/
private theorem exists_lifts (d : ℕ) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin (2 * d + 1), ∃ (χ : ℝ × Phys → ℝ) (K : ℕ → ℕ → ℝ),
      (∀ t y, 0 ≤ t → t < r₀ → y ∈ ball (0 : Phys) r₀ → χ (t, y) = 1) ∧
      BallLift d a r₀ r₁ χ K ∧ (∀ p s, 0 ≤ K p s) ∧ K (d + 4) 2 ≤ C ∧ K (d + 3) 3 ≤ C ∧
        K (d + 3) 2 ≤ C ∧ K (d + 2) 2 ≤ C := by
  choose χ one K hK lift using fun a : Fin (2 * d + 1) => exists_ballLift d a hr₀ hr
  have pos (a) : 0 ≤ K a (d + 4) 2 + K a (d + 3) 3 + K a (d + 3) 2 + K a (d + 2) 2 :=
    add_nonneg (add_nonneg (add_nonneg (hK a _ _) (hK a _ _)) (hK a _ _)) (hK a _ _)
  refine ⟨_, Finset.sum_nonneg (s := Finset.univ) fun a _ => pos a, fun a =>
    ⟨χ a, K a, one a, lift a, hK a, ?_, ?_, ?_, ?_⟩⟩ <;>
  · refine le_trans ?_ (Finset.single_le_sum (fun a _ => pos a) (Finset.mem_univ a))
    linarith [hK a (d + 4) 2, hK a (d + 3) 3, hK a (d + 3) 2, hK a (d + 2) 2]

/-- The jets of a one-tag column from the bounds of the part of degree `d` of its two-tag form. -/
private theorem jet_of_mode {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}
    {T : H →L[ℝ] H} {U : Phys → H} {Z s ρ B C : ℝ} {d : ℕ} {a : Fin (2 * d + 1)}
    {v : Column 6 H} {G : Euclid 6 → H} {χ : ℝ × Phys → ℝ} {K : ℕ → ℕ → ℝ} (hs : 0 < s) (hsρ : s ≤ ρ)
    (hB : 0 ≤ B) (jets : EnergyJets I (tagBall ρ ρ) (d + 3) B (modeColumn T d Z v))
    (source : JetBound (tagBall ρ ρ) (tagOrder (d + 2) 2) B G)
    (one : ∀ t y, 0 ≤ t → t < s → y ∈ ball (0 : Phys) s → χ (t, y) = 1)
    (lift : BallLift d a s ρ χ K) (hK : ∀ p s, 0 ≤ K p s) (h₁ : K (d + 4) 2 ≤ C)
    (h₂ : K (d + 3) 3 ≤ C) (h₃ : K (d + 3) 2 ≤ C) (h₄ : K (d + 2) 2 ≤ C)
    (read : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ ρ → T (v z) = T (U (tagX z))) :
    ∃ J V, OneTagJet I T U Z a s (‖ballWeight s‖ * (C * B)) J V := by
  obtain ⟨L, W, V, h⟩ := lift.mode one hsρ hB jets source hK h₁ h₂ h₃ h₄
  refine ⟨_, _, mean_lifts hs hsρ one h (jets.first.squareBound (zero_mem_tagOrder _ _))
    (mode_coeff T (P := fun x => T (U x)) v read d a Z) fun A hA z => ?_⟩
  rw [modeColumn, maskedTail, maskedTail, ← map_sub, map_smul, hA]

/-- **The jets of a one-tag column.** The radius and the bound depend only on the constants of the
system. -/
theorem exists_one_tag_jet (d : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (κ C₁ C B Z : ℝ)
    (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) : ∃ s > (0:ℝ), s ≤ r ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}
        {T : H →L[ℝ] H} {U : Phys → H}, OneTagSystem I T U Z (d + 6) (2 * d + 5) r κ C₁ C B →
          ∀ a : Fin (2 * d + 1), ∃ J V, OneTagJet I T U Z a s A J V := by
  obtain ⟨Cm, hCm, modes⟩ := exists_system_mode.{0, 0} d hr hr₁ C₁ C κ 0 Z hC₁ hC
  have ρ0 : 0 < r / 2 ^ (d + 6) := by positivity
  have ρr : r / 2 ^ (d + 6) ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
  have half := half_lt_self ρ0
  obtain ⟨Cl, hCl, lifts⟩ := exists_lifts d (half_pos ρ0) half
  refine ⟨_, half_pos ρ0, half.le.trans ρr, ‖ballWeight (r / 2 ^ (d + 6) / 2)‖ * (Cl * (Cm * |B|)),
    by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I T U S a
  obtain ⟨jets, source⟩ := modes S.system (div_le_self hr.le (one_le_pow₀ one_le_two)) le_rfl le_rfl
    (S.mass.mono subset_rfl (le_abs_self B))
  obtain ⟨χ, K, one, lift, hK, h₁, h₂, h₃, h₄⟩ := lifts a
  rw [S.last] at jets
  exact jet_of_mode (half_pos ρ0) half.le (mul_nonneg hCm (abs_nonneg B)) jets source one lift hK h₁
    h₂ h₃ h₄ (S.read.mono fun z h hz => h ⟨hz.1.trans_le ρr, hz.2.trans_le ρr⟩)

end ThermalCrystals.Ground
