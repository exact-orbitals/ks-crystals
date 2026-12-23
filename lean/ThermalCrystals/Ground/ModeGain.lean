module

public import ThermalCrystals.Ground.FormGain
public import ThermalCrystals.Ground.ModeEquation
public import ThermalCrystals.Ground.TailInduction

/-! # One more derivative for the part of one angular degree -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Rules

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : Set (Euclid n)} {S : Set (Multiset (Fin n))} {B B' : ℝ} {f g : Euclid n → H}

/-- A bound for the derivatives of a multiple. -/
theorem JetBound.smul (h : JetBound U S B f) (t : ℝ) :
    JetBound U S (|t| * B) fun z => t • f z :=
  h.fibre (t • ContinuousLinearMap.id ℝ H) (abs_nonneg t) (by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg t) ContinuousLinearMap.norm_id_le)

/-- A bound for the derivatives of a difference. -/
theorem JetBound.sub (h : JetBound U S B f) (h' : JetBound U S B' g) :
    JetBound U S (B + B') fun z => f z - g z := by
  have := h.add (h'.smul (-1))
  simpa only [abs_neg, abs_one, one_mul, neg_smul, one_smul, ← sub_eq_add_neg] using this

/-- Multiplication by a smooth field of operators. -/
theorem JetBound.field {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (h : JetBound U S B f) (openU : IsOpen U) {N : ℕ} {C : ℝ}
    {A : Multiset (Fin n) → Euclid n → H →L[ℝ] V} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : SmoothFamily U N C A) (card : ∀ c ∈ S, c.card ≤ N) :
    JetBound U S (2 ^ N * (C * B)) fun z => A 0 z (f z) := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  have step (i : Fin n) (c) (hc : i ::ₘ c ∈ S) : c.card < N := by
    simpa only [Multiset.card_cons, Nat.succ_le_iff] using card _ hc
  refine ⟨LocalJet.leibniz A J, jet.field openU (fun c hc => hA.cont c (card c hc))
    fun i c hc => hA.deriv i c (step i c hc), ?_, fun b hb => ?_⟩
  · funext z
    simp only [LocalJet.leibniz, Multiset.antidiagonal_zero, Multiset.map_singleton,
      Multiset.sum_singleton]
  have term (r) (hr : r ∈ b.antidiagonal) :
      SquareBound U (C * B) fun z => A r.1 z (J r.2 z) := by
    have eq := Multiset.mem_antidiagonal.mp hr
    have h₁ : r.1 ∈ S := jet.lower (eq ▸ Multiset.le_add_right _ _) hb
    have h₂ : r.2 ∈ S := jet.lower (eq ▸ Multiset.le_add_left _ _) hb
    refine (bound r.2 h₂).of_norm_le hC
      (((jet.mem _ h₂).field openU (hA.cont _ (card _ h₁))).aestronglyMeasurable openU) ?_
    filter_upwards [ae_restrict_mem openU.measurableSet] with z hz
    exact (A r.1 z).le_of_opNorm_le (hA.bound _ (card _ h₁) z hz) _
  have total := SquareBound.multisetSum b.antidiagonal term
  rw [Multiset.map_const', Multiset.sum_replicate, Multiset.card_antidiagonal, nsmul_eq_mul]
    at total
  refine total.mono subset_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC hB))
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (card b hb)

theorem energyValue_weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {I : F →L[ℝ] H} (w : energyGraph n I) (i : Fin n) :
    HasWeakDerivative U {i} (energyValue I w) (energyGradient I i w) :=
  hasWeakDerivative_single.mpr fun φ _ =>
    (HasCoordinateDerivative.of_weakGradient (energyValue_gradient I w) i).weak φ

end Rules

attribute [local instance] InnerProductSpace.complexToReal

section Degree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The part of high degree commutes with a radial factor. -/
theorem regionTail_radial {U : Set (Euclid 6)} (hU : TagProduct U) {η : ℝ → ℝ} (meas : Measurable η)
    (d : ℕ) {u v : Column 6 H}
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → v z = η ‖tagX z‖ • u z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      regionTail U d v z = η ‖tagX z‖ • twoTagTail d u z := by
  have mU := hU.measurableSet
  have hu := Lp.squareBound (U := U) u
  have key := twoTagTail_radial d meas (u := columnOn U u) (v := columnOn U v) (by
    filter_upwards [same, columnOn_ae hu mU, columnOn_ae (Lp.squareBound (U := U) v) mU]
      with z h h₁ h₂
    rw [h₁, h₂]
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem hz, h hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero])
  filter_upwards [key, twoTagTail_local (d := d) hU (columnOn_eq hu mU)] with z h₁ h₂ hz
  rw [regionTail, h₁, h₂ hz]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] {I : F →L[ℝ] H} {χ : Cutoff 6} {U : Set (Euclid 6)}

/-- The gauge keeps the angular degree. -/
theorem gaugedMode_degree (hU : TagProduct U) (one : ∀ z ∈ U, χ z = 1) (d : ℕ) (Z : ℝ)
    (w : energyGraph 6 I) (K : H →L[ℝ] H) :
    (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      regionTail U d (fun z => K (energyValue I (gaugedMode I d Z χ w) z)) z =
        K (energyValue I (gaugedMode I d Z χ w) z)) ∧
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      regionTail U (d + 1) (fun z => K (energyValue I (gaugedMode I d Z χ w) z)) z = 0 := by
  have mU := hU.measurableSet
  have hh := Lp.squareBound (U := U) (energyValue I (gaugedMode I d Z χ w))
  have form := gaugedMode_ae one d Z w
  have meas : Measurable fun r : ℝ => Real.exp (Z / (d + 1) * r) := by fun_prop
  obtain ⟨tail, high⟩ := modeEnergy_tail d w
  have first := regionTail_radial hU meas d form
  have second := regionTail_radial hU meas (d + 1) form
  rw [tail] at first
  rw [high] at second
  constructor
  · filter_upwards [regionTail_fibre (d := d) mU K hh, first, form] with z h₁ h₂ h₃ hz
    rw [h₁, h₂ hz, h₃ hz]
    rfl
  · filter_upwards [regionTail_fibre (d := d + 1) mU K hh, second,
      Lp.coeFn_zero H 2 (volume : Measure (Euclid 6))] with z h₁ h₂ h₃ hz
    rw [h₁, h₂ hz, h₃, Pi.zero_apply, smul_zero, map_zero]

end Degree

section Step

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ}
  {ρ σ c M κ ζ Z : ℝ} {w : energyGraph 6 I}

/-- The mask applied to the source of the gauged equation. -/
private theorem masked_modeSource (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ)
    (A : H →L[ℝ] H) (h : energyGraph 6 I) (z : Euclid 6) : A (S.gaugedModeSource d h z) =
      gauge (Z / (d + 1)) z • A (S.regularMode d z) - (Z / (d + 1)) •
        radialDrift d (fun k z => A (energyGradient I (letterX k) h z))
          (fun z => A (energyValue I h z)) z +
        ((Z / (d + 1)) ^ 2 / 2) • A (energyValue I h z) := by
  simp only [TwoTagSystem.gaugedModeSource, radialDrift, map_add, map_sub, map_smul, map_sum]

end Step

/-- **The masked source of the gauged equation.** It has as many derivatives as the regular part and
one fewer than the column. -/
theorem exists_modeSource_bound.{u, v} (d a : ℕ) (ha : a ≤ d + 2) {ρ₀ ρ₁ σ₀ σ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁) (hρ₁ : ρ₁ ≤ 1) (Z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {ρ σ c M κ ζ B : ℝ}
      {w : energyGraph 6 I} (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) {χ : Cutoff 6}
      (_ : ∀ z ∈ tagBall ρ₁ σ₁, χ z = 1) (A : H →L[ℝ] H),
      JetBound (tagBall ρ₁ σ₁) (tagOrder (a + 1) 2) B
        (fun z => A (energyValue I (gaugedMode I d Z χ w) z)) →
      JetBound (tagBall ρ₁ σ₁) (tagOrder a 2) B
        (fun z => gauge (Z / (d + 1)) z • A (S.regularMode d z)) →
      JetBound (tagBall ρ₀ σ₀) (tagOrder a 2) (C * B)
        (fun z => A (S.gaugedModeSource d (gaugedMode I d Z χ w) z)) := by
  obtain ⟨C, hC, drift⟩ := exists_drift_bound.{u} d 2 ha hρ₀ hσ₀ hρ hσ hρ₁
  refine ⟨1 + |Z / (d + 1)| * C + |(Z / (d + 1)) ^ 2 / 2|, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R ρ σ c M κ ζ B w S χ one A h hG
  have sub := tagBall_mono hρ.le hσ.le
  have lower := isLowerSet_tagOrder a 2
  obtain ⟨low, high⟩ := gaugedMode_degree (tagProduct_tagBall ρ₁ σ₁) one d Z w A
  have first := drift h (g := fun k z => A (energyGradient I (letterX k) (gaugedMode I d Z χ w) z))
    (fun k => (Lp.locallyL2 _).fibre A)
    (fun k => (energyValue_weak _ (letterX k)).fibre (Lp.locallyL2 _) (Lp.locallyL2 _) A) low high
  have second := (h.mono sub lower (fun e he => ⟨he.1.trans a.le_succ, he.2⟩) le_rfl).smul
    ((Z / (d + 1)) ^ 2 / 2)
  have total := ((hG.mono sub lower subset_rfl le_rfl).sub (first.smul (Z / (d + 1)))).add second
  simp only [masked_modeSource]
  exact total.mono subset_rfl lower subset_rfl (le_of_eq (by ring))

private theorem step_constant {c C B : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    B ≤ (1 + C * (1 + c)) * B ∧ C * ((1 + c) * B) ≤ (1 + C * (1 + c)) * B ∧
      c * B ≤ (1 + c) * B ∧ B ≤ (1 + c) * B := by
  have : 0 ≤ C * (1 + c) * B := by positivity
  have : 0 ≤ c * B := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **One gain for one angular degree.** The successor mask has `a + 1` derivatives in the first
tag, with `a ≤ d + 2`, and the regular part of the source has `a`. -/
theorem exists_mode_step.{u, v} (d a : ℕ) (ha : a ≤ d + 2) {ρ₀ ρ₁ σ₀ σ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁) (hρ₁ : ρ₁ ≤ 1) (c κ ζ Z : ℝ)
    (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {ρ σ M B : ℝ}
      {w : energyGraph 6 I} (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) {χ : Cutoff 6}
      (_ : ∀ z ∈ tagBall ρ₁ σ₁, χ z = 1) (j : ℕ), j < L → tagBall ρ₁ σ₁ ⊆ tagBall ρ σ →
      JetBound (tagBall ρ₁ σ₁) (tagOrder (a + 1) 2) B
        (fun z => K j (energyValue I (gaugedMode I d Z χ w) z)) →
      JetBound (tagBall ρ₁ σ₁) (tagOrder a 2) B
        (fun z => gauge (Z / (d + 1)) z • K (j + 1) (S.regularMode d z)) →
      EnergyJets I (tagBall ρ₀ σ₀) (a + 1) (C * B)
        fun z => K (j + 1) (energyValue I (gaugedMode I d Z χ w) z) := by
  obtain ⟨ρ', hρ', hρ''⟩ := exists_between hρ
  obtain ⟨σ', hσ', hσ''⟩ := exists_between hσ
  obtain ⟨C₁, hC₁, source⟩ := exists_modeSource_bound.{u, v} d a ha (hρ₀.trans hρ')
    (hσ₀.trans hσ') hρ'' hσ'' hρ₁ Z
  obtain ⟨C₂, hC₂, step⟩ := exists_ball_step.{u, v} a hρ' hσ' c κ ζ hc
  refine ⟨C₂ * (1 + C₁ * (1 + c)), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R ρ σ M B w S χ one j hj sub h hG
  have mask := S.mask j hj
  have hB : 0 ≤ B := by
    obtain ⟨J, -, -, bound⟩ := h
    exact (bound 0 (zero_mem_tagOrder _ _)).1
  have small := tagBall_mono hρ''.le hσ''.le
  obtain ⟨le₁, le₂, le₃, le₄⟩ := step_constant hc hC₁ hB
  have next : JetBound (tagBall ρ₁ σ₁) (tagOrder (a + 1) 2) ((1 + c) * B)
      fun z => K (j + 1) (energyValue I (gaugedMode I d Z χ w) z) := by
    simp only [mask.split]
    exact (h.fibre mask.factor hc mask.factor_norm).mono subset_rfl (isLowerSet_tagOrder _ _)
      subset_rfl le₃
  have hG' := source S one (K (j + 1)) next
    (hG.mono subset_rfl (isLowerSet_tagOrder _ _) subset_rfl le₄)
  have eq := S.gauged_mode_equation d (isOpen_tagBall ρ' σ') (small.trans sub)
    fun z hz => one z (small hz)
  exact (step S.injective S.contractive mask eq (hB.trans le₁)
    (h.mono small (isLowerSet_tagOrder _ _) subset_rfl le₁)
    (hG'.mono subset_rfl (isLowerSet_tagOrder _ _) subset_rfl le₂)).mono subset_rfl
      (mul_assoc _ _ _).ge

end ThermalCrystals.Ground.LiftRegularity
