module

public import ThermalCrystals.Ground.TwoTagGain
public import ThermalCrystals.Ground.DyadicSum

/-! # The next derivative on a ball and with a power weight

The bound of `two_tag_gain` on a fixed ball, and its sum over the dyadic annuli: a bound with the
weight `r ^ p` of the present order gives the next order with the weight `r ^ (p + 1)`, since each
annulus loses one factor `R⁻¹`.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem squareBound_iff {Q : Set (Euclid n)} {B : ℝ} {f : Euclid n → H} :
    SquareBound Q B f ↔ 0 ≤ B ∧ AEStronglyMeasurable f (volume.restrict Q) ∧
      ∫⁻ z in Q, ‖f z‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by
  have key (hB : 0 ≤ B) (hf : AEStronglyMeasurable f (volume.restrict Q)) :
      eLpNorm f 2 (volume.restrict Q) ≤ ENNReal.ofReal B ↔
        ∫⁻ z in Q, ‖f z‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by
    have := eLpNorm_nnreal_eq_lintegral (p := 2) (by norm_num) hf
    rw [show ((2 : NNReal) : ℝ≥0∞) = 2 by norm_num] at this
    rw [this, one_div, ENNReal.rpow_inv_le_iff (by norm_num), ENNReal.ofReal_pow hB]
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat]
  refine ⟨fun h => ⟨h.1, h.aestronglyMeasurable, (key h.1 h.aestronglyMeasurable).mp h.2⟩,
    fun h => ⟨h.1, (key h.1 h.2.1).mpr h.2.2⟩⟩

/-- The two-tag chart without the axis `x = 0`. -/
def punctured (ρ σ : ℝ) : Set (Euclid 6) := tagBall ρ σ ∩ {z | tagX z ≠ 0}

theorem isOpen_punctured (ρ σ : ℝ) : IsOpen (punctured ρ σ) :=
  (isOpen_tagBall ρ σ).inter (isOpen_ne_fun tagX.continuous continuous_const)

theorem punctured_mono {ρ ρ' σ σ' : ℝ} (hρ : ρ ≤ ρ') (hσ : σ ≤ σ') :
    punctured ρ σ ⊆ punctured ρ' σ' :=
  fun _ hz => ⟨⟨hz.1.1.trans_le hρ, hz.1.2.trans_le hσ⟩, hz.2⟩

theorem tagBall_mono {ρ ρ' σ σ' : ℝ} (hρ : ρ ≤ ρ') (hσ : σ ≤ σ') : tagBall ρ σ ⊆ tagBall ρ' σ' :=
  fun _ hz => ⟨hz.1.trans_le hρ, hz.2.trans_le hσ⟩

/-- Fixed nested cutoffs on a ball. -/
theorem exists_ball_cutoffs {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁) :
    ∃ (Λ : ℝ) (χ ψ : Cutoff 6), StepCutoffs (tagBall ρ₁ σ₁) (tagBall ρ₁ σ₁) Λ χ ψ ∧
      ∀ z ∈ tagBall ρ₀ σ₀, χ z = 1 := by
  set K : Set (Euclid 6) := {z | ‖tagX z‖ ≤ ρ₀ ∧ ‖tagY z‖ ≤ σ₀}
  have compact : IsCompact K := by
    have box : IsCompact (jointTagCoords ⁻¹' (closedBall (0 : Phys) ρ₀ ×ˢ closedBall (0 : Phys)
        σ₀)) :=
      jointTagCoords.toHomeomorph.isCompact_preimage.mpr
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    refine box.of_isClosed_subset ((isClosed_le tagX.continuous.norm continuous_const).inter
      (isClosed_le tagY.continuous.norm continuous_const)) fun z hz => ?_
    exact ⟨mem_closedBall_zero_iff.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩
  obtain ⟨χ, hχ, range, V, -, sub, one⟩ := Cutoff.exists_plateau compact (isOpen_tagBall ρ₁ σ₁)
    fun z hz => ⟨hz.1.trans_lt hρ, hz.2.trans_lt hσ⟩
  obtain ⟨ψ, Λ, cut⟩ := exists_stepCutoffs (isOpen_tagBall ρ₁ σ₁) hχ
    fun z => abs_le.mpr ⟨by linarith [(range z).1], (range z).2⟩
  exact ⟨Λ, χ, ψ, { cut with region := cut.inside }, fun z hz => one z (sub ⟨hz.1.le, hz.2.le⟩)⟩

private theorem enorm_weight (x : ℝ) (hx : 0 ≤ x) (p : ℕ) (u : H) :
    ‖x ^ p • u‖ₑ ^ 2 = ENNReal.ofReal (x ^ (2 * p)) * ‖u‖ₑ ^ 2 := by
  rw [eNorm_smul, mul_pow, Real.eNorm_of_nonneg (pow_nonneg hx p),
    ← ENNReal.ofReal_pow (pow_nonneg hx p), ← pow_mul, mul_comm p 2]

private theorem unweighted_measurable {ρ σ : ℝ} {p : ℕ} {f : Euclid 6 → H}
    (h : AEStronglyMeasurable (fun z => ‖tagX z‖ ^ p • f z) (volume.restrict (punctured ρ σ))) :
    AEStronglyMeasurable f (volume.restrict (punctured ρ σ)) := by
  have inv : AEStronglyMeasurable (fun z : Euclid 6 => (‖tagX z‖ ^ p)⁻¹)
      (volume.restrict (punctured ρ σ)) :=
    ((tagX.continuous.norm.pow p).measurable.inv).aestronglyMeasurable
  refine (inv.smul h).congr ?_
  filter_upwards [ae_restrict_mem (isOpen_punctured ρ σ).measurableSet] with z hz
  have : ‖tagX z‖ ^ p ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz.2)
  change (‖tagX z‖ ^ p)⁻¹ • ‖tagX z‖ ^ p • f z = f z
  rw [smul_smul, inv_mul_cancel₀ this, one_smul]

private theorem annulus_subset {ρ σ R : ℝ} (hR : 0 < R) (le : 4 * R ≤ ρ) :
    tagAnnulus R σ ⊆ punctured ρ σ := fun _ hz =>
  ⟨⟨hz.1.2.trans_le le, hz.2⟩, norm_pos_iff.mp ((half_pos hR).trans hz.1.1)⟩

private theorem annulus_finite {ρ σ R B : ℝ} (hR : 0 < R) (le : 4 * R ≤ ρ) {p : ℕ}
    {f : Euclid 6 → H} (h : SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ p • f z) :
    ∫⁻ z in tagAnnulus R σ, ‖f z‖ₑ ^ 2 < ⊤ := by
  have sub := annulus_subset (σ := σ) hR le
  have pos : 0 < (R / 2) ^ p := pow_pos (half_pos hR) p
  have bound : SquareBound (tagAnnulus R σ) (((R / 2) ^ p)⁻¹ * B) f := by
    refine (h.mono sub le_rfl).of_norm_le (inv_nonneg.mpr pos.le)
      ((unweighted_measurable h.aestronglyMeasurable).mono_measure
        (Measure.restrict_mono sub le_rfl)) ?_
    filter_upwards [ae_restrict_mem (isOpen_tagAnnulus R σ).measurableSet] with z hz
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div pos]
    exact pow_le_pow_left₀ (half_pos hR).le hz.1.1.le p
  exact (squareBound_iff.mp bound).2.2.trans_lt ENNReal.ofReal_lt_top

/-- **Summation over the dyadic annuli.** If a function `v` satisfies the localized bound of the
energy step with the present order `f` and the source `G`, then a weight `r ^ p` on `f` and a weight
`r ^ (p + 1)` on `G` give the weight `r ^ (p + 1)` on `v`. The constant does not depend on the space
of values. -/
theorem weighted_gain.{u} {ρ σ₀ σ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hσ : σ₀ < σ₁) (p N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (s : Finset (Multiset (Fin 6))) (f : Multiset (Fin 6) → Euclid 6 → H)
      (G v : Euclid 6 → H) (A B B' : ℝ), s.card ≤ N → 0 ≤ A → 0 ≤ B → LocallyL2 (punctured ρ σ₁) v →
      (∀ {Q : Set (Euclid 6)} {Λ B B' : ℝ} {χ ψ : Cutoff 6},
        StepCutoffs (punctured ρ σ₁) Q Λ χ ψ → 0 ≤ B → (∀ c ∈ s, SquareBound Q B (f c)) →
          SquareBound Q B' G → ‖cutFunction χ v‖ ≤ A * (Λ * B + B')) →
      (∀ c ∈ s, SquareBound (punctured ρ σ₁) B fun z => ‖tagX z‖ ^ p • f c z) →
      SquareBound (punctured ρ σ₁) B' (fun z => ‖tagX z‖ ^ (p + 1) • G z) →
      SquareBound (punctured (ρ / 2) σ₀) (C * A * (B + B')) fun z => ‖tagX z‖ ^ (p + 1) • v z := by
  obtain ⟨M, hM, cutoffs⟩ := exists_annular_cutoffs hσ
  refine ⟨2 * M * 8 ^ (p + 2) * (N + 1), by positivity, ?_⟩
  intro H _ _ _ s f G v A B B' hN hA hB₀ hv step hf hG
  have openU := isOpen_punctured ρ σ₁
  set U := punctured ρ σ₁ with hU
  have hB'₀ : 0 ≤ B' := hG.1
  set r : Euclid 6 → ℝ := fun z => ‖tagX z‖ with hr
  have mr : Measurable r := tagX.continuous.norm.measurable
  set Y₀ : Set (Euclid 6) := {z | ‖tagY z‖ < σ₀}
  set Y₁ : Set (Euclid 6) := {z | ‖tagY z‖ < σ₁}
  have mY (σ : ℝ) : MeasurableSet {z : Euclid 6 | ‖tagY z‖ < σ} :=
    (isOpen_lt tagY.continuous.norm continuous_const).measurableSet
  have mv : AEMeasurable (fun z => ‖v z‖ₑ ^ 2) (volume.restrict U) :=
    (hv.aestronglyMeasurable openU).eNorm.pow_const 2
  have mf (c) (hc : c ∈ s) : AEMeasurable (fun z => ‖f c z‖ₑ ^ 2) (volume.restrict U) :=
    (unweighted_measurable (hf c hc).aestronglyMeasurable).eNorm.pow_const 2
  have mG : AEMeasurable (fun z => ‖G z‖ₑ ^ 2) (volume.restrict U) :=
    (unweighted_measurable hG.aestronglyMeasurable).eNorm.pow_const 2
  have annulus (R : ℝ) (hR : 0 < R) (le : 4 * R ≤ ρ) :
      ∫⁻ z in {z | R < r z ∧ r z ≤ 2 * R} ∩ Y₀, ‖v z‖ₑ ^ 2 ∂(volume.restrict U) ≤
        ENNReal.ofReal (2 * (A * M) ^ 2) * (ENNReal.ofReal (R⁻¹ ^ 2) *
          (∫⁻ z in {z | R / 2 < r z ∧ r z < 4 * R} ∩ Y₁, ∑ c ∈ s, ‖f c z‖ₑ ^ 2
            ∂(volume.restrict U)) +
          ∫⁻ z in {z | R / 2 < r z ∧ r z < 4 * R} ∩ Y₁, ‖G z‖ₑ ^ 2 ∂(volume.restrict U)) := by
    have sub := annulus_subset (σ := σ₁) hR le
    change _ ≤ _ * (_ * (∫⁻ z in tagAnnulus R σ₁, _ ∂_) + ∫⁻ z in tagAnnulus R σ₁, _ ∂_)
    rw [Measure.restrict_restrict_of_subset sub]
    have split : ∫⁻ z in tagAnnulus R σ₁, ∑ c ∈ s, ‖f c z‖ₑ ^ 2 =
        ∑ c ∈ s, ∫⁻ z in tagAnnulus R σ₁, ‖f c z‖ₑ ^ 2 :=
      lintegral_finsetSum' s fun c hc => (mf c hc).mono_measure (Measure.restrict_mono sub le_rfl)
    set a := ∫⁻ z in tagAnnulus R σ₁, ∑ c ∈ s, ‖f c z‖ₑ ^ 2 with ha
    set b := ∫⁻ z in tagAnnulus R σ₁, ‖G z‖ₑ ^ 2 with hb
    have finA : a ≠ ⊤ := by
      rw [split]
      exact (ENNReal.sum_lt_top.mpr fun c hc => annulus_finite hR le (hf c hc)).ne
    have finB : b ≠ ⊤ := (annulus_finite hR le hG).ne
    have root {a : ℝ≥0∞} (fin : a ≠ ⊤) : ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal (x ^ 2) = a :=
      ⟨Real.sqrt a.toReal, Real.sqrt_nonneg _, by
        rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin]⟩
    obtain ⟨x, hx₀, readA⟩ := root finA
    obtain ⟨y, hy₀, readB⟩ := root finB
    have boundA (c) (hc : c ∈ s) :
        SquareBound (tagAnnulus R σ₁) x (f c) := by
      refine squareBound_iff.mpr ⟨hx₀,
        (unweighted_measurable (hf c hc).aestronglyMeasurable).mono_measure
          (Measure.restrict_mono sub le_rfl), ?_⟩
      rw [readA, split]
      exact Finset.single_le_sum
        (f := fun c => ∫⁻ z in tagAnnulus R σ₁, ‖f c z‖ₑ ^ 2) (fun _ _ => bot_le) hc
    have boundB : SquareBound (tagAnnulus R σ₁) y G :=
      squareBound_iff.mpr ⟨hy₀,
        (unweighted_measurable hG.aestronglyMeasurable).mono_measure
          (Measure.restrict_mono sub le_rfl), readB.ge⟩
    have hR₁ : R ≤ 1 := by linarith
    obtain ⟨χ, ψ, rχ, rψ, one, plateau, supp, slope, slope'⟩ := cutoffs R hR hR₁
    have cut : StepCutoffs U (tagAnnulus R σ₁) (M * R⁻¹) χ ψ :=
      ⟨one_le_mul_of_one_le_of_one_le hM ((one_le_inv₀ hR).mpr hR₁),
        fun z => abs_le.mpr ⟨by linarith [(rχ z).1], (rχ z).2⟩,
        fun z => abs_le.mpr ⟨by linarith [(rψ z).1], (rψ z).2⟩, slope, slope', plateau,
        supp.trans sub, supp⟩
    have bound := step cut hx₀ boundA boundB
    have narrow : SquareBound ({z | R < r z ∧ r z ≤ 2 * R} ∩ Y₀) _ v :=
      .of_cutFunction hv (cut.nested.trans cut.inside)
        (((measurableSet_lt measurable_const mr).inter
          (measurableSet_le mr measurable_const)).inter (mY σ₀))
        (fun z hz => one z hz.1.1.le hz.1.2 hz.2.le) bound
    refine (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
      le_rfl).trans ((squareBound_iff.mp narrow).2.2.trans ?_)
    rw [← readA, ← readB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
      (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : y ≤ M * y := le_mul_of_one_le_left hy₀ hM
    have hRi : 0 < R⁻¹ := inv_pos.mpr hR
    calc (A * (M * R⁻¹ * x + y)) ^ 2 ≤ (A * (M * (R⁻¹ * x + y))) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hA) 2
          linarith
      _ = (A * M) ^ 2 * (R⁻¹ * x + y) ^ 2 := by ring
      _ ≤ (A * M) ^ 2 * (2 * (R⁻¹ ^ 2 * x ^ 2 + y ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (R⁻¹ * x - y)]
      _ = _ := by ring
  have total := dyadic_sum (volume.restrict U) mr
    hρ (mY σ₀) (mY σ₁) _ p annulus
  have sub₀ : punctured (ρ / 2) σ₀ ⊆ {z | 0 < r z ∧ r z ≤ ρ / 2} ∩ Y₀ := fun z hz =>
    ⟨⟨norm_pos_iff.mpr hz.2, hz.1.1.le⟩, hz.1.2⟩
  have subU : punctured (ρ / 2) σ₀ ⊆ U := punctured_mono (by linarith) hσ.le
  refine squareBound_iff.mpr ⟨by positivity, ?_, ?_⟩
  · exact ((mr.pow_const (p + 1)).aestronglyMeasurable.smul
      (hv.aestronglyMeasurable openU)).mono_measure (Measure.restrict_mono subU le_rfl)
  have left : ∫⁻ z in punctured (ρ / 2) σ₀, ‖‖tagX z‖ ^ (p + 1) • v z‖ₑ ^ 2 ≤
      ∫⁻ z in {z | 0 < r z ∧ r z ≤ ρ / 2} ∩ Y₀,
        ENNReal.ofReal (r z ^ (2 * (p + 1))) * ‖v z‖ₑ ^ 2 ∂(volume.restrict U) := by
    simp only [enorm_weight _ (norm_nonneg _)]
    rw [← Measure.restrict_restrict_of_subset subU]
    exact lintegral_mono_set sub₀
  have right₁ : ∫⁻ z in {z | 0 < r z ∧ r z < ρ} ∩ Y₁, ENNReal.ofReal (r z ^ (2 * p)) *
      ∑ c ∈ s, ‖f c z‖ₑ ^ 2 ∂(volume.restrict U) ≤ ENNReal.ofReal (N * B ^ 2) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simp only [Finset.mul_sum, hr, ← enorm_weight _ (norm_nonneg _)]
    rw [lintegral_finsetSum' s fun c hc => (hf c hc).aestronglyMeasurable.eNorm.pow_const 2]
    refine (Finset.sum_le_sum fun c hc => (squareBound_iff.mp (hf c hc)).2.2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hN) _
  have right₂ : ∫⁻ z in {z | 0 < r z ∧ r z < ρ} ∩ Y₁, ENNReal.ofReal (r z ^ (2 * (p + 1))) *
      ‖G z‖ₑ ^ 2 ∂(volume.restrict U) ≤ ENNReal.ofReal (B' ^ 2) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simp only [hr, ← enorm_weight _ (norm_nonneg _)]
    exact (squareBound_iff.mp hG).2.2
  refine left.trans (total.trans ((mul_le_mul_right (add_le_add right₁ right₂) _).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have pow : ((8:ℝ) ^ (p + 2)) ^ 2 = 64 ^ (p + 2) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc 2 * (A * M) ^ 2 * 64 ^ (p + 2) * (N * B ^ 2 + B' ^ 2)
      = ((A * M) ^ 2 * 64 ^ (p + 2)) * (2 * (N * B ^ 2 + B' ^ 2)) := by ring
    _ ≤ ((A * M) ^ 2 * 64 ^ (p + 2)) * (2 * (N + 1) * (B + B')) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h₁ : (0:ℝ) ≤ N := Nat.cast_nonneg N
        have h₂ : (N:ℝ) * B ^ 2 + B' ^ 2 ≤ (N + 1) * (B + B') ^ 2 := by
          nlinarith [mul_nonneg hB₀ hB'₀, mul_nonneg h₁ (mul_nonneg hB₀ hB'₀),
            mul_nonneg h₁ (sq_nonneg B'), sq_nonneg B]
        have h₃ : ((N:ℝ) + 1) * (B + B') ^ 2 ≤ (N + 1) ^ 2 * (B + B') ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith
        nlinarith [sq_nonneg (((N:ℝ) + 1) * (B + B'))]
    _ = (2 * M * 8 ^ (p + 2) * (N + 1) * A * (B + B')) ^ 2 := by
        rw [← pow]; ring

end ThermalCrystals.Ground.LiftRegularity
