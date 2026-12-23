module

public import ThermalCrystals.Ground.OneHoleTraceEvent

/-! Weighted bulk moments and the trace’s 3/2 modulus of continuity imply uniform moments of
translated local occupation counts on the trace. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- A dyadic tail estimate with one extra power gives a moment of the indicated order. -/
private theorem lintegral_pow_le_of_dyadic_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w : Ω → ℝ} (hw : Measurable w) (hOne : ∀ x, 1 ≤ w x) (p : ℕ) (C : ℝ≥0∞)
    (hTail : ∀ j : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ p) * μ {x | (2 : ℝ) ^ j ≤ w x} ≤
        C * (2⁻¹ : ℝ≥0∞) ^ j) :
    (∫⁻ x, ENNReal.ofReal (w x ^ p) ∂μ) ≤ 2 * C := by
  let S (j : ℕ) : Set Ω := {x | (2 : ℝ) ^ j ≤ w x}
  let c (j : ℕ) := ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ p)
  let F (j : ℕ) (x : Ω) := c j * (S j).indicator (fun _ => (1 : ℝ≥0∞)) x
  have hS (j : ℕ) : MeasurableSet (S j) := measurableSet_le measurable_const hw
  have hF (j : ℕ) : Measurable (F j) := (measurable_const.indicator (hS j)).const_mul _
  have hPoint (x : Ω) : ENNReal.ofReal (w x ^ p) ≤ ∑' j, F j x := by
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (hOne x) (by norm_num : (1 : ℝ) < 2)
    have hX : x ∈ S j := hj
    refine (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (zero_le_one.trans (hOne x)) hj'.le p)).trans ?_
    calc
      c j = F j x := by simp [F, indicator_of_mem hX]
      _ ≤ _ := le_tsum (fun i => F i x) j
  calc
    _ ≤ ∫⁻ x, ∑' j, F j x ∂μ := lintegral_mono hPoint
    _ = ∑' j, ∫⁻ x, F j x ∂μ := lintegral_tsum fun j => (hF j).aemeasurable
    _ ≤ ∑' j, C * (2⁻¹ : ℝ≥0∞) ^ j := by
      refine tsum_le_tsum fun j => ?_
      dsimp only [F]
      rw [lintegral_const_mul _ (measurable_const.indicator (hS j))]
      change c j * (∫⁻ x, (S j).indicator 1 x ∂μ) ≤ _
      rw [lintegral_indicator_one (hS j)]
      exact hTail j
    _ = 2 * C := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]

open Interacting Transport

/-- One plus the number of spectators in the projected physical ball. -/
private def traceCountWeight (S : Lattice) (y : Phys) (r : ℝ) {n : ℕ} (p : ColumnIndex n) : ℝ :=
  1 + electronCount (torusBall S y r) p.2.2

private theorem measurable_traceCountWeight (S : Lattice) (y : Phys) (r : ℝ) (n : ℕ) :
    Measurable (traceCountWeight S y r (n := n)) :=
  ((measurable_electronCount (measurableSet_radialCoreBall S y r)).comp
    (measurable_snd.comp measurable_snd)).const_add 1

private theorem traceCountWeight_bounds (S : Lattice) (y : Phys) (r : ℝ) {n : ℕ}
    (p : ColumnIndex n) :
    1 ≤ traceCountWeight S y r p ∧ traceCountWeight S y r p ≤ 1 + (n : ℝ) := by
  obtain ⟨h0, hN⟩ := electronCount_le (torusBall S y r) p.2.2
  unfold traceCountWeight
  constructor <;> linarith

private theorem dyadic_tail_of_real_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w : Ω → ℝ} (hw : Measurable w) (hOne : ∀ x, 1 ≤ w x) (p : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hTail : ∀ j : ℕ,
      μ {x | (2 : ℝ) ^ j ≤ w x} ≤ ENNReal.ofReal (K / ((2 : ℝ) ^ j) ^ (p + 1))) :
    (∫⁻ x, ENNReal.ofReal (w x ^ p) ∂μ) ≤ ENNReal.ofReal (2 * 2 ^ p * K) := by
  have h := lintegral_pow_le_of_dyadic_tail μ hw hOne p (ENNReal.ofReal (2 ^ p * K)) (by
    intro j
    let t : ℝ := 2 ^ j
    have ht : 0 < t := pow_pos (by norm_num) _
    apply (mul_le_mul' le_rfl (hTail j)).trans_eq
    have hEq : ((2 : ℝ) ^ (j + 1)) ^ p * (K / t ^ (p + 1)) = (2 ^ p * K) * (2⁻¹ : ℝ) ^ j := by
      rw [pow_succ, mul_pow, pow_succ, inv_pow]
      change t ^ p * 2 ^ p * (K / (t ^ p * t)) = 2 ^ p * K * t⁻¹
      field_simp
    rw [← ENNReal.ofReal_mul (by positivity), hEq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat])
  convert h using 1
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Every moment of a translated local count is bounded on the harmonic trace. At level `t` the
event estimate is used on the ball of radius `R / t ^ (2m+1)` with a count moment of the ground
law of sufficiently high order. -/
theorem oneHole_trace_count_moments :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ) (r_patch : ℝ), 0 < r_patch → ∀ m_cnt : ℕ,
        ∃ (C_cnt : ℝ) (L_cnt : ℕ), 0 ≤ C_cnt ∧
          ∀ l (hl : 1 ≤ l), L_cnt ≤ l →
            ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y : Phys),
              let S := Λ.supercell l hl
              let n := spectators M l
              let z := oneHoleMaskedTrace E c Z δ k a
              ∫ p, (1 + electronCount (torusBall S y r_patch) p.2.2) ^ (2 * m_cnt) *
                ‖z p‖ ^ 2 ∂columnMeasure S n ≤ C_cnt := by
  intro Λ M c ρ_c Z δ hc hδ k r_window _ m
  obtain ⟨R, C, L₀, hR, hC, hEvent⟩ := oneHole_trace_event_le M c hc hδ k
  let p := 2 * m
  let d := 2 * k + 3
  let q := (p + 1) * d + (p + 1)
  obtain ⟨B, hB, hMoment⟩ := ground_count_moment M r_window q
  let K := C * R ^ 3 + C * B / R ^ d
  have hK : 0 ≤ K := by positivity
  have hConstant : 0 ≤ 2 * (2 : ℝ) ^ p * K := by positivity
  refine ⟨2 * 2 ^ p * K, L₀, hConstant, ?_⟩
  intro l hl hL E a y S n z
  let W := torusBall S y r_window
  let w := traceCountWeight S y r_window (n := n)
  let ν := (columnMeasure S n).withDensity fun x => ‖z x‖ₑ ^ 2
  have hw : Measurable w := measurable_traceCountWeight S y r_window n
  have hOne (x) : 1 ≤ w x := (traceCountWeight_bounds S y r_window x).1
  have hw0 (x) : 0 ≤ w x := zero_le_one.trans (hOne x)
  have hN (X : SectorConfig (M.q * l ^ 3)) : 0 ≤ 1 + electronCount W X := by
    linarith [electronCount_nonneg W X]
  have hTail (j : ℕ) :
      ν {x | (2 : ℝ) ^ j ≤ w x} ≤ ENNReal.ofReal (K / ((2 : ℝ) ^ j) ^ (p + 1)) := by
    let t : ℝ := 2 ^ j
    have ht : 1 ≤ t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    let F : Set (ColumnIndex n) := {x | t ≤ w x}
    have hF : MeasurableSet F := measurableSet_le measurable_const hw
    let Φ (X : SectorConfig (M.q * l ^ 3)) :=
      ENNReal.ofReal (t ^ q)⁻¹ * ENNReal.ofReal ((1 + electronCount W X) ^ q)
    have hCount : Measurable fun X : SectorConfig (M.q * l ^ 3) =>
        ENNReal.ofReal ((1 + electronCount W X) ^ q) :=
      (((measurable_electronCount (measurableSet_radialCoreBall S y r_window)).const_add 1).pow_const
        q).ennreal_ofReal
    have h := hEvent l hl hL E a (A := F) (Φ := Φ) hF (hCount.const_mul _)
      (fun σ X => by simp only [Φ, electronCount_perm]) (R / t ^ (p + 1))
      (div_pos hR (pow_pos ht0 _)) (div_le_self hR.le (one_le_pow₀ ht)) (by
        intro x hx v _
        change 1 ≤ ENNReal.ofReal _ * ENNReal.ofReal _
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [inv_mul_eq_div, one_le_div (pow_pos ht0 _)]
        refine pow_le_pow_left₀ ht0.le (le_trans hx ?_) q
        exact add_le_add le_rfl (FieldWeightedJets.electronCount_le_tagJoin _ W _ _))
    rw [lintegral_const_mul _ hCount] at h
    rw [withDensity_apply _ hF]
    refine h.trans ((add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (hMoment E y)))).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_div]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [div_pow, ← pow_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos ht0 _)
        (pow_le_pow_right₀ ht (by omega))
    · change C / (R / t ^ (p + 1)) ^ d * ((t ^ q)⁻¹ * B) = C * B / R ^ d / t ^ (p + 1)
      rw [div_pow, ← pow_mul, show t ^ q = t ^ ((p + 1) * d) * t ^ (p + 1) from pow_add _ _ _]
      field_simp
  have hMain := dyadic_tail_of_real_bound ν hw hOne p hK hTail
  have hInt : (∫ x, w x ^ p * ‖z x‖ ^ 2 ∂columnMeasure S n) =
      (∫⁻ x, ENNReal.ofReal (w x ^ p) ∂ν).toReal := by
    rw [lintegral_withDensity_eq_lintegral_mul _
        ((Lp.stronglyMeasurable z).measurable.eNorm.pow_const 2)
        (hw.pow_const p).ennreal_ofReal,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => mul_nonneg (pow_nonneg (hw0 x) _) (sq_nonneg _))
        (((hw.pow_const p).mul
          ((Lp.stronglyMeasurable z).measurable.norm.pow_const 2)).aestronglyMeasurable)]
    congr 1
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (pow_nonneg (hw0 x) _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, mul_comm]
    rfl
  change (∫ x, w x ^ p * ‖z x‖ ^ 2 ∂columnMeasure S n) ≤ _
  rw [hInt]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMain).trans_eq
    (ENNReal.toReal_ofReal hConstant)

end ThermalCrystals.Ground
