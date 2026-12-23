module

public import ThermalCrystals.Ground.TransportedFieldEnergy
public import ThermalCrystals.Ground.SelfSubtraction
public import ThermalCrystals.Ground.ShortPairTransport
public import ThermalCrystals.Ground.LocalPairEnergy

/-!
# The pair comparison

For the time-`t` map of a local flow with distortion `ε = exp(K|t|) - 1 ≤ 1`, the electron
pair energy `W_ee` of the transported configuration exceeds that of the configuration by at
most `C ε` times the local energy, with `C` depending on the smear only.

* `localEnergy S G η c R a q`: the field energy and the squared counts (count radius
  `5a`) on the ball of radius `R + a`, plus the short pairs of the projected ball of
  radius `R`.
* `pairEnergy_transport`: the comparison for almost every configuration, from the exact
  self subtraction at the configuration and at its transport (the constants cancel), the
  moving-smear comparison for the smear energy, the short-kernel comparison for transported
  pairs, and the count of close pairs.
* `pairEnergy_transport_of_greenSmear`: the same statement with `GreenSmear a η.profile` as the
  only hypothesis on the smear.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

section PairComparison

variable {n : ℕ}

/-- The three energies at the scales used by the comparison: field energy
and squared counts on the ball of radius `R + a`, count radius `5a`, short pairs touching the
ball of radius `R`. -/
def localEnergy (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (R a : ℝ)
    (q : Fin n → Cell × Fin 2) : ℝ :=
  localFieldEnergy S G η c (closedBall 0 (R + a)) q +
    localCountSq S c (closedBall 0 (R + a)) (5 * a) q +
    localPairEnergy S η (torusBall S c R) q

/-! ### Signs -/

private theorem localFieldEnergy_nonneg' (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys)
    (O : Set Phys) (q : Fin n → Cell × Fin 2) : 0 ≤ localFieldEnergy S G η c O q := by
  rw [localFieldEnergy_eq]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem localCountSq_nonneg' (S : Lattice) (c : Phys) (O : Set Phys) (r : ℝ)
    (q : Fin n → Cell × Fin 2) : 0 ≤ localCountSq S c O r q := by
  unfold localCountSq
  exact integral_nonneg fun _ => sq_nonneg _

private theorem distortion_nonneg {c : Phys} {R K K₂ : ℝ} {v : Phys → Phys}
    {φ : ℝ → Phys → Phys} (h : LocalFlow c R K K₂ v φ) (t : ℝ) : 0 ≤ distortion K t := by
  unfold distortion
  linarith [Real.one_le_exp (mul_nonneg h.isField.nonneg (abs_nonneg t))]

/-! ### The pointwise comparison -/

/-- The short pair sum of the transported configuration: each pair gains at most
`ε (w_a + B)`, and only pairs touching the flow ball at separation at most `4a` gain. -/
private theorem shortPairSum_transport {a : ℝ} {η : NeutralSmear} {B : ℝ}
    (hη : GreenSmear a η.profile) (hB : SmearKernelFacts a η.profile B) {S : Lattice} {c : Phys}
    {R K K₂ : ℝ} {v : Phys → Phys} {φ : ℝ → Phys → Phys} (h : LocalFlow c R K K₂ v φ)
    (hR : 0 ≤ R) (hfit : ChartFits S (R + 4 * a)) {t : ℝ} (hε : distortion K t ≤ 1)
    (q : Fin n → Cell × Fin 2) :
    pairEnergy (positiveShort S η) (configPush S c (φ t) q) ≤
      pairEnergy (positiveShort S η) q +
        distortion K t * localPairEnergy S η (torusBall S c R) q +
        distortion K t * B * pairCount S (torusBall S c R) (4 * a) q := by
  have hε0 := distortion_nonneg h t
  unfold pairEnergy localPairEnergy pairCount
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have key := shortPair_transport a η B hη hB S c R K K₂ v φ h hR hfit t hε (q i).1 (q j).1
  have hw : 0 ≤ positiveShort S η ((q i).1 - (q j).1) := le_max_right _ _
  change positiveShort S η (cellPush S c (φ t) (q i).1 - cellPush S c (φ t) (q j).1) ≤ _
  by_cases hA : (q i).1 ∈ torusBall S c R ∨ (q j).1 ∈ torusBall S c R
  · by_cases hC : (q i).1 - (q j).1 ∈ torusBall S 0 (4 * a)
    · rw [ite_eq_left (And.intro hA hC)] at key
      rw [ite_eq_left hA, ite_eq_left (And.intro hA hC)]
      linarith
    · rw [ite_eq_right (not_and_of_not_right _ hC)] at key
      rw [ite_eq_left hA, ite_eq_right (not_and_of_not_right _ hC)]
      nlinarith [mul_nonneg hε0 hw]
  · rw [ite_eq_right (not_and_of_not_left _ hA)] at key
    rw [ite_eq_right hA, ite_eq_right (not_and_of_not_left _ hA)]
    linarith

/-- **Pair comparison for almost every configuration.**
`W_ee(φ_t X) - W_ee(X) ≤ C ε (F_O + Q_O + P_O)(X)` with `ε = exp(K|t|) - 1 ≤ 1` and `C`
depending on the smear only. For the constant `C₁` of `transportedField_comparison` and the bound
`B` of the smooth part of the kernel, the proof gives `C = 3 C₁ / 2 + 1 + 3 B / (8π a³)`. -/
theorem pairEnergy_transport (a : ℝ) (η : NeutralSmear) (B : ℝ) (hη : GreenSmear a η.profile)
    (hB : SmearKernelFacts a η.profile B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : Lattice) (G : Cell → ℝ), IsPeriodicGreen S G → GreenSplit S G η →
    ∀ (c : Phys) (R K K₂ : ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys),
    LocalFlow c R K K₂ v φ → 0 ≤ R → ChartFits S (R + 5 * a) →
    ∀ t : ℝ, distortion K t ≤ 1 → ∀ n : ℕ, ∀ᵐ q ∂fermionConfigMeasure S n,
      pairEnergy G (configPush S c (φ t) q) - pairEnergy G q ≤
        C * distortion K t * localEnergy S G η c R a q := by
  obtain ⟨C₁, hC₁, hD⟩ := transportedField_comparison a η hη
  have ha := hη.radius_pos
  have hB0 := hB.bound_nonneg
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 3 / (8 * Real.pi * a ^ 3) := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκdef]; positivity
  refine ⟨3 / 2 * C₁ + 1 + B * κ, by positivity, ?_⟩
  intro S G hG hs c R K K₂ v φ h hR hfit t hε n
  have hε0 := distortion_nonneg h t
  have hmp : MeasurePreserving (configPush S c (φ t) (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n) :=
    configPush_flow_measurePreserving S c R K K₂ v φ h (chartFits_mono hfit (by linarith)) t
  have hE1 := selfSubtraction S G η hG hs n
  filter_upwards [hE1, hmp.quasiMeasurePreserving.ae hE1] with q h1 h2
  have hexp : a * Real.exp (K * |t|) ≤ 5 * a := by
    have h3 : Real.exp (K * |t|) ≤ 2 := by
      unfold distortion at hε
      linarith
    nlinarith
  have hsmear := hD S G hG c R K K₂ v φ h hR (chartFits_mono hfit (by linarith)) t (5 * a) hε
    hexp n q
  have hshort := shortPairSum_transport hη hB h hR (chartFits_mono hfit (by linarith)) hε q
  have hcount := pairCount_le_localCountSq S c R a ha n q
  rw [← hκdef] at hcount
  have hF := localFieldEnergy_nonneg' S G η c (closedBall 0 (R + a)) q
  have hQ := localCountSq_nonneg' S c (closedBall 0 (R + a)) (5 * a) q
  have hP := localPairEnergy_nonneg S η (torusBall S c R) q
  unfold localEnergy
  generalize localFieldEnergy S G η c (closedBall 0 (R + a)) q = F at hsmear hF ⊢
  generalize localCountSq S c (closedBall 0 (R + a)) (5 * a) q = Q at hsmear hcount hQ ⊢
  generalize localPairEnergy S η (torusBall S c R) q = P at hshort hP ⊢
  generalize pairCount S (torusBall S c R) (4 * a) q = pc at hshort hcount
  generalize distortion K t = ε at hε hε0 hsmear hshort ⊢
  have hsqrt : Real.sqrt (F * Q) ≤ (F + Q) / 2 := by
    rw [show (F + Q) / 2 = Real.sqrt (((F + Q) / 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (F - Q)])
  have s1 : C₁ * ε * Real.sqrt (F * Q) ≤ C₁ * ε * ((F + Q) / 2) :=
    mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hC₁ hε0)
  have s2 : C₁ * ε ^ 2 * Q ≤ C₁ * ε * Q := by
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC₁) hQ
  have s3 : ε * B * pc ≤ ε * B * (κ * Q) :=
    mul_le_mul_of_nonneg_left hcount (mul_nonneg hε0 hB0)
  have s4 : 0 ≤ ε * (3 / 2 * C₁ * P + F + Q + B * κ * (F + P)) :=
    mul_nonneg hε0 (by positivity)
  rw [h1, h2]
  linarith [hsmear, hshort, s1, s2, s3, s4]

/-- The electron pair energy increase bound for a radial smear satisfying the Green smear
hypotheses. -/
theorem pairEnergy_transport_of_greenSmear (a : ℝ) (η : NeutralSmear)
    (hη : GreenSmear a η.profile) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : Lattice) (G : Cell → ℝ), IsPeriodicGreen S G →
    ∀ (c : Phys) (R K K₂ : ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys),
    LocalFlow c R K K₂ v φ → 0 ≤ R → ChartFits S (R + 5 * a) →
    ∀ t : ℝ, distortion K t ≤ 1 → ∀ n : ℕ, ∀ᵐ q ∂fermionConfigMeasure S n,
      pairEnergy G (configPush S c (φ t) q) - pairEnergy G q ≤
        C * distortion K t * localEnergy S G η c R a q := by
  obtain ⟨B, hB⟩ := smearKernelFacts_of_greenSmear hη
  obtain ⟨C, hC, h⟩ := pairEnergy_transport a η B hη hB
  exact ⟨C, hC, fun S G hG => h S G hG (greenSplit_of_greenSmear hη hG)⟩

end PairComparison

end Transport

end ThermalCrystals.Ground
