module

public import ThermalCrystals.Ground.ModeGain
public import ThermalCrystals.Ground.TailBound

/-!
# The first `d + 2` derivatives of the part of degree `d` in the cusp gauge

The bounds for the parts of high degree of the column give the part of degree `d` and its regular
source `d + 2` derivatives in the first tag without a weight. The gauge keeps them, because both
vanish on the axis to the order `d + 1`.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

section Column

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {K : H →L[ℝ] H} {v : Column 6 H} {d : ℕ} {r B : ℝ}

/-- The bounds for the tails of degree at most `d + 1` at all orders at most `d + 2`. -/
def StartBound (K : H →L[ℝ] H) (v : Column 6 H) (d : ℕ) (r B : ℝ) : Prop :=
  ∀ J, 1 ≤ J → J ≤ d + 2 → ∀ e ≤ d + 1, TailState K v J e r r B

theorem StartBound.nonneg (h : StartBound K v d r B) : 0 ≤ B :=
  (h 1 le_rfl (by omega) 0 (by omega)).order.nonneg

/-- The masked tail of degree `e` as a tail on the region. -/
private theorem tail_masked (e : ℕ) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured r r →
    regionTail (punctured r r) e (fun z => K (v z)) z = maskedTail K e v z :=
  regionTail_masked (tagProduct_punctured r r) K v

private theorem StartBound.weighted (h : StartBound K v d r B) {e : ℕ} (he : e ≤ d + 1) :
    Weighted r r (min (d + 2) (e + 1) : ℕ) (d + 2) 2 B
      (regionTail (punctured r r) e fun z => K (v z)) :=
  (h (d + 2) (by omega) le_rfl e he).order.congr (tail_masked e)

private theorem StartBound.tempered (h : StartBound K v d r B) {e : ℕ} (he : e ≤ d + 1) :
    Tempered r r (e + 2) (d + 2) 2 B (regionTail (punctured r r) e fun z => K (v z)) := by
  have bound : TailBound (d + 2) e r B (maskedTail K e v) :=
    .of_states (K := K) (fun J hJ hJ' => ⟨v, h J hJ hJ' e he, .of_forall fun _ _ => rfl⟩) (by omega)
  exact (bound.tempered (h.weighted he |>.congr ((tail_masked e).mono fun z h hz =>
    (h hz).symm)).locallyL2).congr (tail_masked e)

/-- The masked part of degree `d` of the column `v` in the cusp gauge `exp (κ_d ‖x‖)`, where
`κ_d = Z / (d + 1)`. -/
def modeColumn (K : H →L[ℝ] H) (d : ℕ) (Z : ℝ) (v : Column 6 H) (z : Euclid 6) : H :=
  gauge (Z / (d + 1)) z • (maskedTail K d v z - maskedTail K (d + 1) v z)

/-- A bounded operator of the fibre and the part of degree `d`. -/
private theorem tail_fibre_sub {U : Set (Euclid 6)} (mU : MeasurableSet U) (A : H →L[ℝ] H)
    {f g : Euclid 6 → H} (hf : SquareBound U B f)
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → A (f z) = g z) (d : ℕ) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), A (regionTail U d f z - regionTail U (d + 1) f z) =
      regionTail U d g z - regionTail U (d + 1) g z := by
  have hf' := hf.fibre A (norm_nonneg A) le_rfl
  have hg := hf'.congr ((ae_restrict_iff' mU).mpr (eq.mono fun z h hz => (h hz).symm))
  have h (e) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), A (regionTail U e f z) = regionTail U e g z :=
    (regionTail_fibre (d := e) mU A hf).mono fun z h =>
      h.symm.trans (congrFun (regionTail_congr hf' hg mU eq) z)
  filter_upwards [h d, h (d + 1)] with z h₁ h₂
  exact (A.map_sub _ _).trans (congrArg₂ _ h₁ h₂)

end Column

/-- **The regular potential.** The parts of the regular source of degree at least `e`, for `e = d`
and `e = d + 1`, have `d + 2` derivatives on a ball and vanish on the axis to the order `d + 1`. -/
private theorem exists_regular_start.{u} (d e : ℕ) (he : d ≤ e) (he' : e ≤ d + 1) {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hr₁ : r₁ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {M B : ℝ} {R : ℕ} {A : H →L[ℝ] H} {v : Column 6 H}
      {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H}, 0 ≤ M → 2 * d + 5 ≤ R →
      SmoothFamily (tagBall r₁ r₁) R M m → StartBound A v d r₁ B →
      JetBound (tagBall r₀ r₀) (tagOrder (d + 2) 2) (C * (M * B))
        (regionTail (punctured r₁ r₁) e fun z => m 0 z (A (v z))) ∧
      Weighted r₀ r₀ (d + 1 : ℕ) (d + 2) 2 (C * (M * B))
        (regionTail (punctured r₁ r₁) e fun z => m 0 z (A (v z))) := by
  obtain ⟨C₁, hC₁, ball⟩ := exists_regular_tail_bound.{u} (d + 2) 2 e (by omega) hr₀ hr₀ hr hr hr₁
  obtain ⟨C₂, hC₂, axis⟩ := exists_regular_tail.{u} (d + 2) (d + 2) 2 e
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro H _ _ _ _ M B R A v m hM hR hm h
  have hB := h.nonneg
  have hv := (Lp.squareBound (U := punctured r₁ r₁) v).fibre A (norm_nonneg A) le_rfl
  have hMB : 0 ≤ M * B := by positivity
  constructor
  · exact (ball hM (by omega) hm hv fun e' he'' => h.tempered (by omega)).mono subset_rfl
      (isLowerSet_tagOrder _ _) subset_rfl (mul_le_mul_of_nonneg_right (by linarith) hMB)
  · exact ((axis (hr₀.trans hr) hr₁ hM (by omega) hm hv fun e' he'' => h.weighted
      (by omega)).lower hr₁ (by push_cast; omega)).mono hr.le hr.le le_rfl le_rfl
        (mul_le_mul_of_nonneg_right (by linarith) hMB)

section Start

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ}
  {r c M κ ζ Z : ℝ} {w : energyGraph 6 I}

/-- The masked part of degree `d` in the cusp gauge, in terms of the masked tails. -/
theorem masked_gaugedMode {χ : Cutoff 6} (one : ∀ z ∈ tagBall r r, χ z = 1) (d : ℕ)
    (Z : ℝ) (w : energyGraph 6 I) (A : H →L[ℝ] H) : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      z ∈ tagBall r r → A (energyValue I (gaugedMode I d Z χ w) z) =
        modeColumn A d Z (energyValue I w) z := by
  filter_upwards [gaugedMode_ae one d Z w, modeEnergy_ae d w] with z h₁ h₂ hz
  exact (congrArg A ((h₁ hz).trans (congrArg _ h₂))).trans
    ((A.map_smul _ _).trans (congrArg _ (A.map_sub _ _)))

/-- The masked regular source of one degree, in terms of the finer mask. -/
private theorem masked_regularMode (S : TwoTagSystem I N K L R r r c M κ ζ Z w) (d : ℕ) {j : ℕ}
    (hj : j < L) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), K (j + 1) (S.regularMode d z) =
      regionTail (punctured r r) d (fun z => S.regularFamily j 0 z (K j (energyValue I w z))) z -
        regionTail (punctured r r) (d + 1)
          (fun z => S.regularFamily j 0 z (K j (energyValue I w z))) z :=
  tail_fibre_sub (isOpen_punctured r r).measurableSet (K (j + 1)) S.regular_squareBound
    (.of_forall fun z hz => S.regular_mask j hj z hz.1 _) d

end Start

/-- **The part of degree `d` and its regular source.** In the cusp gauge both have `d + 2`
derivatives in the first tag. -/
theorem exists_mode_start.{u, v} (d : ℕ) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hr₁ : r₁ ≤ 1)
    (M Z : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {c κ ζ B : ℝ}
      {w : energyGraph 6 I} (S : TwoTagSystem I N K L R r₁ r₁ c M κ ζ Z w) {χ : Cutoff 6}
      (_ : ∀ z ∈ tagBall r₁ r₁, χ z = 1) (j : ℕ), j < L → 2 * d + 5 ≤ R →
      StartBound (K j) (energyValue I w) d r₁ B →
      JetBound (tagBall r₀ r₀) (tagOrder (d + 2) 2) (C * B)
        (fun z => K j (energyValue I (gaugedMode I d Z χ w) z)) ∧
      JetBound (tagBall r₀ r₀) (tagOrder (d + 2) 2) (C * B)
        (fun z => gauge (Z / (d + 1)) z • K (j + 1) (S.regularMode d z)) := by
  obtain ⟨C₁, hC₁, low⟩ := exists_regular_start.{u} d d le_rfl (by omega) hr₀ hr hr₁
  obtain ⟨C₂, hC₂, high⟩ := exists_regular_start.{u} d (d + 1) (by omega) le_rfl hr₀ hr hr₁
  obtain ⟨C, hC, gauged⟩ := exists_gauge_jetBound.{u} (Z / (d + 1)) (d + 2) 2
  refine ⟨C * 2 + C * (C₁ * M + C₂ * M), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R c κ ζ B w S χ one j hj hR h
  have hB := h.nonneg
  have openU := isOpen_tagBall r₀ r₀
  have sub := tagBall_mono hr.le hr.le
  have zero := zero_mem_tagOrder (d + 2) 2
  have small := hr.le.trans hr₁
  have order : ((d + 2 : ℕ) : ℤ) ≤ ((d + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
  constructor
  · have s₁ := h (d + 2) (by omega) le_rfl d (by omega)
    have s₂ := h (d + 2) (by omega) le_rfl (d + 1) le_rfl
    have weight := ((s₁.order.lower hr₁ (q' := (d + 1 : ℕ)) (by push_cast; omega)).sub
      (s₂.order.lower hr₁ (q' := (d + 1 : ℕ)) (by push_cast; omega))).mono hr.le hr.le le_rfl
        le_rfl le_rfl
    have jet := ((s₁.ball le_rfl).sub (s₂.ball (by omega))).mono sub (isLowerSet_tagOrder _ _)
      subset_rfl le_rfl
    refine ((gauged small order weight jet).congr zero openU ?_).mono subset_rfl
      (isLowerSet_tagOrder _ _) subset_rfl ?_
    · exact (masked_gaugedMode one d Z w (K j)).mono fun z h hz => h (sub hz)
    · nlinarith [mul_nonneg (mul_nonneg hC (add_nonneg (mul_nonneg hC₁ hM) (mul_nonneg hC₂ hM))) hB]
  · obtain ⟨jet₁, weight₁⟩ := low hM hR (S.regular j hj) h
    obtain ⟨jet₂, weight₂⟩ := high hM hR (S.regular j hj) h
    refine ((gauged small order (weight₁.sub weight₂) (jet₁.sub jet₂)).congr zero openU ?_).mono
      subset_rfl (isLowerSet_tagOrder _ _) subset_rfl ?_
    · exact (masked_regularMode S d hj).mono fun z h _ => congrArg _ h
    · nlinarith [mul_nonneg hC hB]

end ThermalCrystals.Ground.LiftRegularity
