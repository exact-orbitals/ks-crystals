module

public import ThermalCrystals.Ground.FirstTagSourceLimit
public import ThermalCrystals.Ground.RetainedMaskedColumn
public import ThermalCrystals.Ground.RetainedPairIncrement
public import ThermalCrystals.Ground.RetainedTagTaylor
public import ThermalCrystals.Ground.WeakPoissonLimit
public import ThermalCrystals.Ground.WeakPoissonOddPart

/-! # The limit equation from the source of the first tag

In the equation of the mode `(d, a)` with the test `τ` the main part of the first-tag source, the
form term, the Taylor polynomial of the second-tag potential and the pair interaction at `x = 0`
are bounded and converge. The rest is at most a multiple of `radius ^ 5`. So the limit solves the
limit equation `P.LimitEquation d a τ K` (`limitEquation_of_firstTag`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport AxisBootstrap

section Limits

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f f' : ℕ → α → ℂ} {F F' : α → ℂ}

/-- Up to null sets the functions `f n` converge to `F`, and one constant bounds all but finitely
many of them. -/
private def BoundedLimit (μ : Measure α) (f : ℕ → α → ℂ) (F : α → ℂ) : Prop :=
  (∃ A : ℝ, ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ ∧ ∀ᵐ x ∂μ, ‖f n x‖ ≤ A) ∧
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))

private theorem BoundedLimit.add (h : BoundedLimit μ f F) (h' : BoundedLimit μ f' F') :
    BoundedLimit μ (fun n x => f n x + f' n x) fun x => F x + F' x := by
  obtain ⟨⟨A, hA⟩, l⟩ := h
  obtain ⟨⟨B, hB⟩, l'⟩ := h'
  refine ⟨⟨A + B, ?_⟩, ?_⟩
  · filter_upwards [hA, hB] with n a b
    refine ⟨a.1.add b.1, ?_⟩
    filter_upwards [a.2, b.2] with x ha hb
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  · filter_upwards [l, l'] with x a b
    exact a.add b

private theorem BoundedLimit.mul (h : BoundedLimit μ f F) (h' : BoundedLimit μ f' F') :
    BoundedLimit μ (fun n x => f n x * f' n x) fun x => F x * F' x := by
  obtain ⟨⟨A, hA⟩, l⟩ := h
  obtain ⟨⟨B, hB⟩, l'⟩ := h'
  refine ⟨⟨A * B, ?_⟩, ?_⟩
  · filter_upwards [hA, hB] with n a b
    refine ⟨a.1.mul b.1, ?_⟩
    filter_upwards [a.2, b.2] with x ha hb
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  · filter_upwards [l, l'] with x a b
    exact a.mul b

private theorem BoundedLimit.sum {J : Type*} [Fintype J] {f : J → ℕ → α → ℂ} {F : J → α → ℂ}
    (h : ∀ j, BoundedLimit μ (f j) (F j)) :
    BoundedLimit μ (fun n x => ∑ j, f j n x) fun x => ∑ j, F j x := by
  classical
  refine Finset.induction_on (motive := fun s =>
    BoundedLimit μ (fun n x => ∑ j ∈ s, f j n x) fun x => ∑ j ∈ s, F j x) Finset.univ ?_ ?_
  · simp only [Finset.sum_empty]
    exact ⟨⟨0, Eventually.of_forall fun n => ⟨aestronglyMeasurable_const, by simp⟩⟩,
      ae_of_all _ fun x => tendsto_const_nhds⟩
  · intro j s hj hs
    simp only [Finset.sum_insert hj]
    exact (h j).add hs

variable {d : ℕ} {T : ℝ}

private theorem BoundedLimit.of_locallyUniform {f : ℕ → Chart d → ℂ} {F : Chart d → ℂ}
    (cf : ∀ n, Continuous (f n)) (cF : Continuous F) (h : TendstoLocallyUniformly f F atTop) :
    BoundedLimit (volume.restrict (ball 0 T)) f F := by
  have K := isCompact_closedBall (0 : Chart d) T
  obtain ⟨A, hA⟩ := K.exists_bound_of_continuousOn cF.continuousOn
  have u := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact K).mp
    h.tendstoLocallyUniformlyOn
  refine ⟨⟨A + 1, ?_⟩, ae_of_all _ fun z =>
    (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ z)⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u 1 one_pos] with n hn
  refine ⟨(cf n).aestronglyMeasurable, ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_⟩
  have near := (hn z (ball_subset_closedBall hz)).le
  rw [dist_comm, dist_eq_norm] at near
  have tri := norm_add_le (F z) (f n z - F z)
  rw [add_sub_cancel] at tri
  exact tri.trans (add_le_add (hA z (ball_subset_closedBall hz)) near)

private theorem BoundedLimit.const {C : Chart d → ℂ} (hC : Continuous C) :
    BoundedLimit (volume.restrict (ball 0 T)) (fun _ => C) C :=
  .of_locallyUniform (fun _ => hC) hC fun _ hu _ =>
    ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

private theorem radius_le_one {z : Chart d} (hz : z ∈ ball (0 : Chart d) (1 / 2)) :
    radius z ≤ 1 := by
  have h := mem_ball_zero_iff.mp hz
  have h₁ := (norm_fst_le z).trans_lt h
  have h₂ := (norm_snd_le z).trans_lt h
  refine Real.sqrt_le_one.mpr ?_
  nlinarith [norm_nonneg z.1, norm_nonneg z.2]

/-- The sum of an error of order four with a small odd part and an error of order five has the same
two bounds. -/
private theorem error_bounds {R E : Chart d → ℂ} {B B' : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 2)
    (hB' : 0 ≤ B') (cR : ContinuousOn R (ball 0 T))
    (bR : ∀ z ∈ ball (0 : Chart d) T, ‖R z‖ ≤ B * radius z ^ (4 : ℝ))
    (oR : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ z ∈ ball (0 : Chart d) r,
      ‖R z - R (z.1, -z.2)‖ ≤ δ * radius z ^ (4 : ℝ))
    (mE : AEStronglyMeasurable E (volume.restrict (ball 0 T)))
    (bE : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), ‖E z‖ ≤ B' * radius z ^ 5) :
    IntegrableOn (fun z => R z + E z) (ball 0 T) ∧
      (∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T),
        ‖R z + E z‖ ≤ (B + B') * radius z ^ (4 : ℝ)) ∧
      ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) r),
        ‖(R z + E z) - (R (z.1, -z.2) + E (z.1, -z.2))‖ ≤ δ * radius z ^ (4 : ℝ) := by
  have four (z : Chart d) : radius z ^ (4 : ℝ) = radius z ^ 4 := by
    exact_mod_cast Real.rpow_natCast (radius z) 4
  simp only [four] at bR oR ⊢
  have r0 (z : Chart d) : 0 ≤ radius z := Real.sqrt_nonneg _
  have bound : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T),
      ‖R z + E z‖ ≤ (B + B') * radius z ^ 4 := by
    filter_upwards [bE, ae_restrict_mem measurableSet_ball] with z hz hb
    have small : radius z ^ 5 ≤ radius z ^ 4 :=
      pow_le_pow_of_le_one (r0 z) (radius_le_one (ball_subset_ball hT' hb)) (by norm_num)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (bR z hb)
      (hz.trans (mul_le_mul_of_nonneg_left small hB')))
  refine ⟨?_, bound, fun δ hδ => ?_⟩
  · have c : Continuous fun z : Chart d => (B + B') * radius z ^ 4 :=
      (radius_continuous.pow 4).const_mul _
    exact ((c.continuousOn.integrableOn_compact (isCompact_closedBall 0 T)).mono_set
      ball_subset_closedBall).mono' ((cR.aestronglyMeasurable measurableSet_ball).add mE) bound
  · obtain ⟨r, hr, cap⟩ := oR (δ / 2) (half_pos hδ)
    have t : Tendsto (fun z : Chart d => 2 * B' * radius z) (𝓝 0) (𝓝 0) :=
      (radius_continuous.const_mul (2 * B')).tendsto' _ _ (by rw [radius_zero, mul_zero])
    obtain ⟨s, hs, near⟩ := Metric.eventually_nhds_iff_ball.mp
      (t.eventually_lt_const (half_pos hδ))
    refine ⟨min T (min r s), lt_min hT (lt_min hr hs), ?_⟩
    have sub : ball (0 : Chart d) (min T (min r s)) ⊆ ball 0 T := ball_subset_ball (min_le_left _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub bE,
      ae_restrict_of_ae_restrict_of_subset sub (ae_reflection bE),
      ae_restrict_mem measurableSet_ball] with z h h' hz
    rw [radius_reflection] at h'
    have hz' := ball_subset_ball (min_le_right _ _) hz
    have first := cap z (ball_subset_ball (min_le_left _ _) hz')
    have rest : 2 * B' * radius z * radius z ^ 4 ≤ δ / 2 * radius z ^ 4 :=
      mul_le_mul_of_nonneg_right (near z (ball_subset_ball (min_le_right _ _) hz')).le
        (pow_nonneg (r0 z) 4)
    calc _ = ‖(R z - R (z.1, -z.2)) + (E z - E (z.1, -z.2))‖ := congrArg _ (by ring)
      _ ≤ ‖R z - R (z.1, -z.2)‖ + (‖E z‖ + ‖E (z.1, -z.2)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ δ * radius z ^ 4 := by nlinarith

end Limits

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

private theorem BoundedLimit.lowerPart {d : ℕ} {T : ℝ} {f : ℕ → Chart d → ℂ} {F : Chart d → ℂ}
    (h : BoundedLimit (volume.restrict (ball 0 T)) f F) :
    BoundedLimit (volume.restrict (ball 0 T)) (fun n => U.lowerPart d false (f n))
      (U.lowerPart d false F) := by
  have c : Continuous fun z : Chart d => (Real.exp (-(twoHoleKappa (centreCharge M c) d * ‖z.1‖ +
    centreCharge M U.nucleus * ‖z.2‖)) : ℂ) := by fun_prop
  exact (BoundedLimit.const c).mul h

/-- The pairing of a mode with a test vector. -/
private def pairing (n d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (z : Chart d) : ℂ :=
  inner ℂ (P.testColumn n τ) (P.toModeChart.modeValue n d a z)

private theorem pairing_limit (d : ℕ) (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex) (T : ℝ) :
    BoundedLimit (volume.restrict (ball 0 T)) (fun n => P.pairing n d a τ) (P.value d a τ) :=
  .of_locallyUniform (fun n => continuous_const.inner (P.modeValue_continuous n (by omega) a))
    (P.value_continuous d (by omega) a τ) (P.value_tendsto d (by omega) a τ)

/-- The pairing of a mode with a test vector in the form space. -/
private def formPairing (n d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (z : Chart d) : ℂ :=
  inner ℂ (P.test n τ) (P.toModeChart.formValue n d a z)

attribute [local instance] InnerProductSpace.complexToReal in
private theorem formValue_continuous (n : ℕ) {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) :
    Continuous (P.toModeChart.formValue n d a) := by
  obtain ⟨_, _, embed⟩ := mixed_pointValue (2 * d + 3) 3 (d + 3) 2 (by omega) (by decide)
  exact (embed _ _ (P.jets n d (by omega) a).form_jet).1

private theorem formPairing_limit (d : ℕ) (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex)
    (T : ℝ) : BoundedLimit (volume.restrict (ball 0 T)) (fun n => P.formPairing n d a τ)
      (P.energy d a τ) :=
  .of_locallyUniform (fun n => continuous_const.inner (P.formValue_continuous n hd a))
    (P.energy_continuous d (by omega) a τ) (P.energy_tendsto d (by omega) a τ)

/-- The change of the pair interaction with `y` at `x = 0`. -/
private def pairChange (n : ℕ) (y : Phys) : ℝ :=
  twoHoleSelectedPairIncrement (P.green n) (reducePosition (U.cell (P.index n)) c)
    (reducePosition (U.cell (P.index n)) U.nucleus) 0 y

private theorem pairChange_limit (d : ℕ) {T : ℝ} (hT : T ≤ ‖U.separation‖ / 2) :
    BoundedLimit (volume.restrict (ball (0 : Chart d) T))
      (fun n z => ((P.shift - P.pairChange n z.2 : ℝ) : ℂ))
      fun z => ((P.shift - (‖U.separation + z.2‖⁻¹ - ‖U.separation‖⁻¹) : ℝ) : ℂ) := by
  have snd {z : Chart d} (hz : z ∈ ball (0 : Chart d) T) : ‖z.2‖ < ‖U.separation‖ / 2 :=
    (norm_snd_le z).trans_lt ((mem_ball_zero_iff.mp hz).trans_le hT)
  have eq (n : ℕ) (y : Phys) : P.pairChange n y =
      P.greenLift n (U.separation + y) - P.greenLift n U.separation := by
    rw [pairChange, twoHoleSelectedPairIncrement_eq_lift, sub_zero]
    rfl
  obtain ⟨C, _, bound⟩ := P.greenLift_bounds
  refine ⟨⟨|P.shift| + (C 0 + C 0), ?_⟩, ?_⟩
  · filter_upwards [bound] with n hn
    have mem {z : Chart d} (hz : z ∈ ball (0 : Chart d) T) :
        U.separation + z.2 ∈ ball U.separation (‖U.separation‖ / 2) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact snd hz
    have le {w : Phys} (hw : w ∈ ball U.separation (‖U.separation‖ / 2)) :
        |P.greenLift n w| ≤ C 0 := by
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact (hn w hw).2 0
    have centre : U.separation ∈ ball U.separation (‖U.separation‖ / 2) :=
      mem_ball_self (half_pos (norm_pos_iff.mpr U.separation_ne_zero))
    constructor
    · have c : ContinuousOn (fun z : Chart d => P.pairChange n z.2) (ball 0 T) := by
        simp only [eq]
        refine ContinuousOn.sub (fun z hz => ?_) continuousOn_const
        exact ((hn _ (mem hz)).1.continuousAt.comp (f := fun z : Chart d => U.separation + z.2)
          (by fun_prop)).continuousWithinAt
      exact (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sub c)).aestronglyMeasurable measurableSet_ball
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, eq]
      exact (abs_sub _ _).trans (add_le_add le_rfl
        ((abs_sub _ _).trans (add_le_add (le (mem hz)) (le centre))))
  · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub
      (P.pairIncrement_tendsto ((snd hz).trans_le (half_le_self (norm_nonneg _)))))

/-- The terms of the Taylor polynomial of the second-tag potential; `none` is the term with the
unchanged test. -/
private abbrev SecondWord := Option (Σ k : Fin 4, Fin (k + 1) → Fin 3)

/-- The test of a term: `τ` with the monomial of the term put in front of it. -/
private def SecondWord.test (τ : TestIndex) : SecondWord → TestIndex
  | none => τ
  | some ⟨k, ι⟩ => ((true, ⟨k + 1, ι⟩) :: τ.1, τ.2)

/-- The coefficient of a term at `y`: `s y`, or minus a Taylor monomial. -/
private def SecondWord.coeff (s : Phys → ℝ) (y : Phys) : SecondWord → ℂ
  | none => (s y : ℂ)
  | some ⟨k, ι⟩ => -(((Nat.factorial (k + 1) : ℝ)⁻¹ * ∏ i, y (ι i) : ℝ) : ℂ)

private theorem secondWord_sum (n : ℕ) (τ : TestIndex) (s : Phys → ℝ) (y : Phys)
    (v : U.Column (P.index n)) :
    ∑ j : SecondWord, j.coeff s y * inner ℂ (P.testColumn n (j.test τ)) v =
      (s y : ℂ) * inner ℂ (P.testColumn n τ) v - inner ℂ (P.taylorTest n τ true 4 y) v := by
  rw [Fintype.sum_option, sub_eq_add_neg]
  refine congrArg _ ?_
  rw [taylorTest, sum_inner, Fintype.sum_sigma, ← Finset.sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range (fun k => -inner ℂ (∑ ι : Fin (k + 1) → Fin 3,
      (((Nat.factorial (k + 1) : ℝ)⁻¹ * ∏ i, y (ι i) : ℝ) : ℂ) •
        (P.space n).evaluation (P.test n ((true, ⟨k + 1, ι⟩) :: τ.1, τ.2))) v)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal, ← neg_mul]
  rfl

/-- The equation of a mode in the cell `n`, tested on the chart, without the gauges. -/
private theorem tested_equation {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex) (n : ℕ)
    {T : ℝ} (hT : T ≤ P.r) {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 T) :
    ∫ z, (-(1 / 2 : ℝ) * (coordinateLaplacian (fun X => φ (X, z.2)) z.1 +
          coordinateLaplacian (fun y => φ (z.1, y)) z.2) -
        (centreCharge M c / ‖z.1‖ + centreCharge M U.nucleus / ‖z.2‖) * φ z) •
          U.lowerPart d false (P.pairing n d a τ) z =
      ∫ z, φ z • (P.firstTagSource n d a τ z - U.lowerPart d false (fun z =>
        P.formPairing n d a τ z + P.secondTagTerm n τ z.2 (P.toModeChart.modeValue n d a z) -
          ((P.shift - P.pairChange n z.2 : ℝ) : ℂ) * P.pairing n d a τ z) z) := by
  have sub : ball (0 : Chart d) T ⊆ ball 0 P.r ×ˢ ball 0 P.r := by
    rw [ball_prod_same]
    exact ball_subset_ball hT
  refine Eq.trans (integral_congr_ae ?_) ((P.chart_equation_split n d hd a τ φ hφ hc
    (hs.trans sub)).trans (integral_congr_ae (ae_of_all _ fun z => ?_)))
  · filter_upwards [P.masked_coefficient n (e := d) (by omega) a d] with z hz
    by_cases h : z ∈ tsupport φ
    · obtain ⟨h₁, h₂⟩ := sub (hs h)
      have hz := hz (mem_ball_zero_iff.mp h₁) (mem_ball_zero_iff.mp h₂)
      refine congrArg _ ?_
      rw [P.modeValue_radial n (by omega) a (X' := z.1) (by rw [PiLp.norm_single, norm_norm])] at hz
      rw [← P.test_mask n τ, GroundCell.symbolMult_symm, hz]
      exact (inner_smul_right_eq_smul _ _ _).symm
    · rw [← laplacian_eq_slices hφ,
        image_eq_zero_of_notMem_tsupport fun h' => h (laplacian_tsupport _ h'),
        image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero, sub_zero, zero_smul, zero_smul]
  · have gauge : Real.exp (-twoHoleKappa (centreCharge M c) d * ‖z.1‖ -
        centreCharge M U.nucleus * ‖z.2‖) = Real.exp (-(twoHoleKappa (centreCharge M c) d * ‖z.1‖ +
          centreCharge M U.nucleus * ‖z.2‖)) := congrArg _ (by ring)
    simp only [gauge]
    refine congrArg _ ?_
    simp only [firstTagSource, RetainedChart.gauge, lowerPart, Bool.false_eq_true, ite_false,
      ← smul_sub]
    refine congrArg _ (congrArg _ ?_)
    simp only [formPairing, pairing, pairChange, testColumn, Complex.ofReal_sub]
    ring

private theorem lowerPart_le {d : ℕ} (f : Chart d → ℂ) (z : Chart d) :
    ‖U.lowerPart d false f z‖ ≤ ‖f z‖ := by
  have := centreCharge_nonneg M c
  have := centreCharge_nonneg M U.nucleus
  rw [lowerPart, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
  unfold twoHoleKappa
  positivity

private theorem radialMode_eq {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (σ : TestIndex)
    (z : Chart d) : P.radialMode d a σ ‖z.1‖ z.2 = U.lowerPart d false (P.value d a σ) z := by
  have n : ‖(EuclideanSpace.single 0 ‖z.1‖ : MixedSobolev.PartialWaveSpace d)‖ = ‖z.1‖ := by
    rw [PiLp.norm_single, norm_norm]
  simp only [radialMode, lowerPart, Bool.false_eq_true, ite_false]
  rw [P.value_radial d (by omega) a σ _ z.1 z.2 (mem_univ _) n, n]

/-- The error of the Taylor polynomial of the second-tag potential. -/
private def secondError (n d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (z : Chart d) : ℂ :=
  P.secondTagTerm n τ z.2 (P.toModeChart.modeValue n d a z) -
    inner ℂ (P.taylorTest n τ true 4 z.2) (P.toModeChart.modeValue n d a z)

private theorem secondError_measurable {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex)
    (n : ℕ) {T : ℝ} (hT : T ≤ P.r) : AEStronglyMeasurable (U.lowerPart d false
      (P.secondError n d a τ)) (volume.restrict (ball 0 T)) := by
  have cm := P.modeValue_continuous n (e := d) (by omega) a
  have ct : Continuous fun z : Chart d => P.taylorTest n τ true 4 z.2 := by
    unfold taylorTest
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun ι _ => ?_
    exact Continuous.smul (f := fun z : Chart d =>
      (((Nat.factorial (j + 1) : ℝ)⁻¹ * ∏ i, z.2 (ι i) : ℝ) : ℂ)) (by fun_prop) continuous_const
  have cs : ContinuousOn (P.secondError n d a τ) (ball 0 T) :=
    (P.secondTagTerm_continuousOn n τ cm continuous_snd fun z hz => mem_ball_zero_iff.mpr
      ((norm_snd_le z).trans_lt ((mem_ball_zero_iff.mp hz).trans_le hT))).sub
        (ct.inner cm).continuousOn
  have cg : Continuous fun z : Chart d => Real.exp (-(twoHoleKappa (centreCharge M c) d * ‖z.1‖ +
    centreCharge M U.nucleus * ‖z.2‖)) := by fun_prop
  exact (cg.continuousOn.smul cs).aestronglyMeasurable measurableSet_ball

/-- **The limit equation** follows from the limit of the first-tag source. -/
theorem limitEquation_of_firstTag {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex)
    {K : Phys → ℂ} (h : P.FirstTagLimit d a τ K) : P.LimitEquation d a τ K := by
  obtain ⟨T₀, hT₀, I, _, e, b, σ, C, R, B, g, he, hC, hK, cR, bR, oR, hg, limg⟩ := h
  have sep : 0 < ‖U.separation‖ := norm_pos_iff.mpr U.separation_ne_zero
  obtain ⟨T, hT, t₀, tr, ts, th⟩ : ∃ T > (0 : ℝ), T ≤ T₀ ∧ T ≤ P.r ∧ T ≤ ‖U.separation‖ / 2 ∧
      T ≤ 1 / 2 := by
    refine ⟨min (min T₀ P.r) (min (‖U.separation‖ / 2) (1 / 2)),
      lt_min (lt_min hT₀ P.r_pos) (lt_min (half_pos sep) (by norm_num)), ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have sub : ball (0 : Chart d) T ⊆ ball 0 T₀ := ball_subset_ball t₀
  have small {p : Chart d → Prop} (hp : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T₀), p z) :
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), p z :=
    ae_restrict_of_ae_restrict_of_subset sub hp
  have le := Measure.restrict_mono_set (volume : Measure (Chart d)) sub
  let s (n : ℕ) (y : Phys) := P.shift - P.pairChange n y
  let t (y : Phys) := P.shift - (‖U.separation + y‖⁻¹ - ‖U.separation‖⁻¹)
  have coeff (j : SecondWord) : BoundedLimit (volume.restrict (ball (0 : Chart d) T))
      (fun n z => j.coeff (s n) z.2) fun z => j.coeff t z.2 := by
    obtain _ | ⟨k, ι⟩ := j
    · exact P.pairChange_limit d ts
    · refine .const ?_
      change Continuous fun z : Chart d =>
        -(((Nat.factorial (k + 1) : ℝ)⁻¹ * ∏ i, z.2 (ι i) : ℝ) : ℂ)
      fun_prop
  have first : BoundedLimit (volume.restrict (ball 0 T)) g _ :=
    ⟨⟨B, hg.mono fun n hn => ⟨hn.2.1.mono_measure le, small (hn.2.2.mono fun z hz => hz.1)⟩⟩,
      small limg⟩
  have rest := BoundedLimit.lowerPart (U := U)
    (((BoundedLimit.const (continuous_const (y := (-1 : ℂ)))).mul
      (P.formPairing_limit d hd a τ T)).add
        (BoundedLimit.sum fun j => (coeff j).mul (P.pairing_limit d hd a (j.test τ) T)))
  obtain ⟨⟨A, hA⟩, limG⟩ := first.add rest
  obtain ⟨⟨A', hA'⟩, limu⟩ := BoundedLimit.lowerPart (U := U) (P.pairing_limit d hd a τ T)
  obtain ⟨B₂, second⟩ := P.secondTagTerm_bound d hd τ
  have : IsFiniteMeasure (volume.restrict (ball (0 : Chart d) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have cr : Continuous fun z : Chart d => (|B| + |B₂|) * radius z ^ 5 :=
    (radius_continuous.pow 5).const_mul _
  have r0 (z : Chart d) : 0 ≤ radius z := Real.sqrt_nonneg _
  obtain ⟨E, mE, bE, eqn⟩ := exists_limit_error (T := T) (Z := centreCharge M c)
    (ζ := centreCharge M U.nucleus) (A := max A A') (h := fun z => (|B| + |B₂|) * radius z ^ 5)
    (e := fun n z => (P.firstTagSource n d a τ z - g n z) -
      U.lowerPart d false (P.secondError n d a τ) z)
    (hA'.mono fun n hn => ⟨hn.1, hn.2.mono fun z hz => hz.trans (le_max_right _ _)⟩) limu
    (hA.mono fun n hn => ⟨hn.1, hn.2.mono fun z hz => hz.trans (le_max_left _ _)⟩) limG
    (fun z => by have := r0 z; positivity)
    (MemLp.of_bound cr.aestronglyMeasurable (|B| + |B₂|) (by
      refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
      rw [Real.norm_of_nonneg (by have := r0 z; positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (r0 z) (radius_le_one (ball_subset_ball th hz)))))
    (hg.mono fun n hn => ⟨((hn.1.sub hn.2.1).mono_measure le).sub
      (P.secondError_measurable hd a τ n tr), by
        filter_upwards [small hn.2.2, ae_restrict_mem measurableSet_ball] with z hz hb
        have y := mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt
          ((mem_ball_zero_iff.mp hb).trans_le tr))
        have yr : ‖z.2‖ ^ 5 ≤ radius z ^ 5 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le z).trans (norm_le_radius z)) 5
        have h₂ : ‖P.secondError n d a τ z‖ ≤ |B₂| * radius z ^ 5 :=
          (second n a z y).trans (mul_le_mul (le_abs_self _) yr (by positivity) (abs_nonneg _))
        rw [add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hz.2.trans (mul_le_mul_of_nonneg_right
          (le_abs_self _) (pow_nonneg (r0 z) 5))) ((lowerPart_le _ z).trans h₂))⟩)
    (fun φ hφ hc hs => Eventually.of_forall fun n => by
      refine (P.tested_equation hd a τ n tr hφ hc hs).trans (integral_congr_ae
        (ae_of_all _ fun z => congrArg _ ?_))
      have sum := P.secondWord_sum n τ (s n) z.2 (P.toModeChart.modeValue n d a z)
      simp only [lowerPart, Bool.false_eq_true, ite_false, pairing, sum, secondError,
        Complex.real_smul, s]
      ring)
  obtain ⟨iR, bR', oR'⟩ := error_bounds hT th (by positivity) (cR.mono sub)
    (fun z hz => bR z (sub hz)) oR mE bE
  refine ⟨T, hT, I ⊕ SecondWord, inferInstance, Sum.elim e fun _ => d,
    fun | .inl i => b i | .inr _ => a, Sum.elim σ fun j => j.test τ,
    Sum.elim C fun j y => j.coeff t y, fun z => R z + E z, _, ?_, ?_,
    hK.mono (ball_subset_ball t₀), iR, bR', oR', ?_⟩
  · rintro (i | j)
    exacts [he i, hd]
  · rintro (i | j)
    · exact (hC i).mono (ball_subset_ball t₀)
    · obtain _ | ⟨k, ι⟩ := j
      · refine Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub
          (ContDiffOn.sub (fun y hy => ?_) contDiffOn_const))
        have ne : U.separation + y ≠ 0 := fun h0 => by
          have far := (mem_ball_zero_iff.mp hy).trans_le (ts.trans (half_le_self sep.le))
          rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at far
          exact far.ne rfl
        exact (((contDiffAt_norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).comp y
          (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
      · refine ContDiff.contDiffOn ?_
        change ContDiff ℝ 1 fun y : Phys =>
          -(((Nat.factorial (k + 1) : ℝ)⁻¹ * ∏ i, y (ι i) : ℝ) : ℂ)
        exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          (contDiff_prod fun i _ => by fun_prop))).neg
  · have split (z : Chart d) : U.lowerPart d false (fun z => -1 * P.energy d a τ z +
        ∑ j : SecondWord, j.coeff t z.2 * P.value d a (j.test τ) z) z =
        -U.lowerPart d false (P.energy d a τ) z +
          ∑ j : SecondWord, j.coeff t z.2 * P.radialMode d a (j.test τ) ‖z.1‖ z.2 := by
      simp only [P.radialMode_eq hd, lowerPart, Bool.false_eq_true, ite_false, Complex.real_smul,
        mul_add, Finset.mul_sum]
      refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
    refine cast (congrArg _ (funext fun z => ?_)) eqn
    rw [split, combinedSource, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
