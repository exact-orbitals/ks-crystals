import ThermalCrystals.Ground.OneHoleTraceCount
import ThermalCrystals.Ground.OneHoleResidualAssembly
import ThermalCrystals.SharedWardFrozenChart

/-! # Translated count moments of a one-hole harmonic trace

Local weighted bulk moments and the `3/2` trace modulus give a tail bound
on balls whose radii decrease with the count threshold. The dyadic sum
then gives the exact translated count clause of Statement (2).
-/

noncomputable section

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
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans (hOne x)) hj'.le p)).trans ?_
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

/-- Estimate the mass of the projected trace from the average mass of a projected
profile on a smaller ball, with the error given by the (3/2) trace modulus. -/
private theorem projected_trace_sq_le_average {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {u : PartialWaveSpace k → H} (z : H) {A s : ℝ} (hA : 0 ≤ A)
    (hs : 0 < s) (P : H →L[ℂ] H) (hP : ‖P‖ ≤ 1)
    (hu : MemLp u 2 ((volume : Measure (PartialWaveSpace k)).restrict (ball 0 s)))
    (hTrace : ∀ᵐ X ∂((volume : Measure (PartialWaveSpace k)).restrict (ball 0 s)),
      ‖u X - z‖ ≤ A * ‖X‖ ^ (3 / 2 : ℝ)) :
    ‖P z‖ ^ 2 ≤
      2 * (∫ X in ball (0 : PartialWaveSpace k) s, ‖P (u X)‖ ^ 2) /
        (volume : Measure (PartialWaveSpace k)).real (ball 0 s) + 2 * A ^ 2 * s ^ 3 := by
  let B := ball (0 : PartialWaveSpace k) s
  let μ := (volume : Measure (PartialWaveSpace k)).restrict B
  let v := (volume : Measure (PartialWaveSpace k)).real B
  have hv : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hs).ne' measure_ball_lt_top.ne
  have : IsFiniteMeasure μ := by
    unfold μ B
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hPU : MemLp (fun X => P (u X)) 2 μ := P.comp_memLp' hu
  have hI : Integrable (fun X => ‖P (u X)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hPU.aestronglyMeasurable).mp hPU
  have hBound : ∀ᵐ X ∂μ, ‖P z‖ ^ 2 ≤ 2 * ‖P (u X)‖ ^ 2 + 2 * A ^ 2 * s ^ 3 := by
    filter_upwards [hTrace, ae_restrict_mem (μ := (volume : Measure (PartialWaveSpace k)))
      (s := B) measurableSet_ball] with X hX hIn
    have hDecay : ‖P (z - u X)‖ ≤ A * s ^ (3 / 2 : ℝ) := by
      calc
        ‖P (z - u X)‖ ≤ ‖P‖ * ‖z - u X‖ := P.le_opNorm _
        _ ≤ 1 * ‖z - u X‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
        _ = ‖u X - z‖ := by rw [one_mul, norm_sub_rev]
        _ ≤ A * ‖X‖ ^ (3 / 2 : ℝ) := hX
        _ ≤ A * s ^ (3 / 2 : ℝ) := by
          have hRadius : ‖X‖ < s := mem_ball_zero_iff.mp hIn
          gcongr
    have hTri : ‖P z‖ ≤ ‖P (u X)‖ + A * s ^ (3 / 2 : ℝ) := by
      calc
        ‖P z‖ = ‖P (u X) + P (z - u X)‖ := by rw [← map_add, add_sub_cancel]
        _ ≤ ‖P (u X)‖ + ‖P (z - u X)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl hDecay
    have hS : (s ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = s ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      ‖P z‖ ^ 2 ≤ (‖P (u X)‖ + A * s ^ (3 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hTri 2
      _ ≤ 2 * ‖P (u X)‖ ^ 2 + 2 * (A * s ^ (3 / 2 : ℝ)) ^ 2 := by
        nlinarith only [sq_nonneg (‖P (u X)‖ - A * s ^ (3 / 2 : ℝ))]
      _ = _ := by rw [mul_pow, hS]; ring
  have hInt := integral_mono_ae (integrable_const (‖P z‖ ^ 2))
    ((hI.const_mul 2).add (integrable_const (2 * A ^ 2 * s ^ 3))) hBound
  change (∫ _ : PartialWaveSpace k, ‖P z‖ ^ 2 ∂μ) ≤
    (∫ X : PartialWaveSpace k, 2 * ‖P (u X)‖ ^ 2 + 2 * A ^ 2 * s ^ 3 ∂μ) at hInt
  rw [integral_add (hI.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    integral_const, smul_eq_mul, smul_eq_mul] at hInt
  have hVol : μ.real univ = v := by simp [μ, v, measureReal_def]
  rw [hVol] at hInt
  change ‖P z‖ ^ 2 ≤ 2 * (∫ X, ‖P (u X)‖ ^ 2 ∂μ) / v + 2 * A ^ 2 * s ^ 3
  apply (mul_le_mul_iff_of_pos_right hv).mp
  rw [add_mul, div_mul_cancel₀ _ hv.ne']
  simpa only [mul_comm] using hInt

open PhysicalBoundary Transport

theorem chartColumn_memLp_on_ball {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 ≤ r) (hFit : ChartFits (Λ.supercell l hl) r) :
    MemLp (E.chartColumn c) 2 ((volume : Measure Phys).restrict (ball 0 r)) := by
  let S := Λ.supercell l hl
  let D := hardyChartRegion S (centredChart S c)
  have hm : MeasurePreserving (cellPoint S) (volume.restrict D) (cellMeasure S) :=
    SharedWard.project_chart_preserving S (centredChart S c)
  have hSub : ball c r ⊆ D :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans
      (closedBall_subset_chartRegion hFit c))
  have hLp : MemLp (fun x => E.column (cellPoint S x)) 2 (volume.restrict (ball c r)) :=
    (E.column_memLp.comp_measurePreserving hm).mono_measure (Measure.restrict_mono hSub le_rfl)
  have hShift : MeasurePreserving (fun X : Phys => c + X)
      ((volume : Measure Phys).restrict (ball 0 r)) (volume.restrict (ball c r)) := by
    have h := (measurePreserving_add_left (volume : Measure Phys) c).restrict_preimage
      (measurableSet_ball (x := c) (ε := r))
    have he : (fun X : Phys => c + X) ⁻¹' ball c r = ball 0 r := by
      ext X
      simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rwa [he] at h
  rw [show E.chartColumn c = (fun x => E.column (cellPoint S x)) ∘ (fun X => c + X) from
    funext (E.chartColumn_eq c)]
  exact hLp.comp_measurePreserving hShift

theorem enorm_sq_spectatorMul {S : Lattice} {n : ℕ} (f : ColumnIndex n → ℝ)
    (hf : Measurable f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) (u : ColumnSpace S n) :
    ‖spectatorMul S n f u‖ₑ ^ 2 =
      ∫⁻ p, ENNReal.ofReal (f p ^ 2) * ‖u p‖ₑ ^ 2 ∂columnMeasure S n := by
  let v := spectatorMul S n f u
  have hFinite := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hNorm := norm_sq_toLp (Lp.memLp v)
  rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable v)] at hNorm
  change ‖v‖ₑ ^ 2 = _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hNorm, ENNReal.ofReal_toReal hFinite.ne]
  apply lintegral_congr_ae
  filter_upwards [spectatorMul_coe hf hB u] with p hp
  change v p = _ at hp
  rw [hp, eNorm_mul, mul_pow, ← ofReal_norm (f p : ℂ), Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private def traceCountWeight (S : Lattice) (y : Phys) (r : ℝ) {n : ℕ} (p : ColumnIndex n) : ℝ :=
  1 + taggedCount (radialCoreBall S y r) p.2.2

private theorem measurable_traceCountWeight (S : Lattice) (y : Phys) (r : ℝ) (n : ℕ) :
    Measurable (traceCountWeight S y r (n := n)) :=
  ((measurable_taggedCount (measurableSet_radialCoreBall S y r)).comp
    (measurable_snd.comp measurable_snd)).const_add 1

private theorem traceCountWeight_bounds (S : Lattice) (y : Phys) (r : ℝ) {n : ℕ} (p : ColumnIndex n) :
    1 ≤ traceCountWeight S y r p ∧ traceCountWeight S y r p ≤ 1 + (n : ℝ) := by
  obtain ⟨h0, hN⟩ := taggedCount_le (radialCoreBall S y r) p.2.2
  unfold traceCountWeight
  constructor <;> linarith

/-- The fixed-radius lifted profile has complete translated count moments in the bulk. -/
private theorem oneHole_weighted_lift_mass_bound {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {Z δ R : ℝ} (hZ : 0 ≤ Z) (hδ : 0 < δ) (hR : 0 < R) (hRb : R ≤ oneHolePhysRadius Λ δ)
    (k : ℕ) (r : ℝ) (q : ℕ) :
    ∃ (B : ℝ) (L₀ : ℕ), 0 ≤ B ∧
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y : Phys),
        let S := Λ.supercell l hl
        let n := spectators M l
        let w := traceCountWeight S y r (n := n)
        let T := spectatorMul S n (fun p => w p ^ q)
        (∫⁻ X in ball (0 : PartialWaveSpace k) R,
          ‖T (oneHoleMaskedLiftedProfile E c Z δ k a X)‖ₑ ^ 2) ≤ ENNReal.ofReal B := by
  obtain ⟨C, L₁, hC, hBound⟩ := oneHole_masked_chart_count_bound M hδ r (2 * q)
  obtain ⟨L₂, hFit⟩ := chartFits_supercell Λ R
  let κ := oneHoleCuspRate Z k
  let bArea := (partialWaveArea k).toReal
  have hArea := partialWaveArea_ne_top k
  let B := bArea * Real.exp (κ * R) ^ 2 * C
  refine ⟨B, max L₁ L₂, by dsimp [B]; positivity, ?_⟩
  intro l hl hL E a y S n w T
  let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
  have hSM : StronglyMeasurable (E.chartColumn c) :=
    E.chartColumn_stronglyMeasurable c
  have hChart := chartColumn_memLp_on_ball E c hR.le (hFit l hl ((le_max_right _ _).trans hL))
  have hMass := gauged_harmonic_lift_weighted_mass_le hSM (T.comp b)
    (oneHoleCuspRate_nonneg hZ k) hChart k a
  change (∫⁻ X in ball (0 : PartialWaveSpace k) R,
      ‖T (oneHoleMaskedLiftedProfile E c Z δ k a X)‖ₑ ^ 2) ≤
    partialWaveArea k * ENNReal.ofReal (Real.exp (κ * R)) ^ 2 *
      ∫⁻ x in ball (0 : Phys) R, ‖(T.comp b) (E.chartColumn c x)‖ₑ ^ 2 at hMass
  have hWeight (x : Phys) : ‖(T.comp b) (E.chartColumn c x)‖ₑ ^ 2 =
      ∫⁻ p, ENNReal.ofReal (w p ^ (2 * q) * ‖b (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n := by
    have hw : Measurable w := measurable_traceCountWeight S y r n
    have hw0 (p : ColumnIndex n) : 0 ≤ w p := zero_le_one.trans (traceCountWeight_bounds S y r p).1
    have hwB (p : ColumnIndex n) : |w p ^ q| ≤ (1 + (n : ℝ)) ^ q := by
      rw [abs_of_nonneg (pow_nonneg (hw0 p) _)]
      exact pow_le_pow_left₀ (hw0 p) (traceCountWeight_bounds S y r p).2 _
    change ‖spectatorMul S n (fun p => w p ^ q) (b (E.chartColumn c x))‖ₑ ^ 2 = _
    rw [enorm_sq_spectatorMul _ (hw.pow_const q) hwB]
    apply lintegral_congr
    intro p
    rw [← pow_mul, mul_comm q 2, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (hw0 p) _)]
  have hCnt : (∫⁻ x in ball (0 : Phys) R, ‖(T.comp b) (E.chartColumn c x)‖ₑ ^ 2) ≤
      ENNReal.ofReal C := by
    simp_rw [hWeight]
    refine (lintegral_mono_set (ball_subset_ball hRb)).trans ?_
    exact hBound l hl ((le_max_left _ _).trans hL) E c y
  refine hMass.trans ((mul_le_mul' le_rfl hCnt).trans_eq ?_)
  symm
  dsimp only [B, bArea]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hArea, ENNReal.ofReal_pow (Real.exp_pos _).le]

/-- At level `t` on the ball of radius `R / t ^ a`, the bulk term and the trace term both
decay like `t ^ (-e)` when `a * d + e ≤ 2 * q` and `e ≤ 3 * a`. -/
private theorem trace_tail_factor {t R V A B : ℝ} (ht : 1 ≤ t) (hR : 0 < R)
    (hV : 0 < V) (hB : 0 ≤ B) {a d e q : ℕ} (hq : a * d + e ≤ 2 * q) (he : e ≤ 3 * a) :
    2 * (B / t ^ (2 * q)) / (V * (R / t ^ a) ^ d) + 2 * A ^ 2 * (R / t ^ a) ^ 3 ≤
      (2 * B / (V * R ^ d) + 2 * A ^ 2 * R ^ 3) / t ^ e := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h1 : (2 * (B / t ^ (2 * q))) / (V * (R / t ^ a) ^ d) ≤
      (2 * B / (V * R ^ d)) / t ^ e := by
    have hPow := pow_le_pow_right₀ ht hq
    calc
      _ ≤ (2 * (B / t ^ (a * d + e))) / (V * (R / t ^ a) ^ d) := by
        have hs : 0 < R / t ^ a := div_pos hR (pow_pos ht0 _)
        gcongr
      _ = _ := by
        rw [div_pow, ← pow_mul, pow_add]
        field_simp
  refine (add_le_add h1 ?_).trans_eq (add_div _ _ _).symm
  have hPow : t ^ e ≤ t ^ (a * 3) := pow_le_pow_right₀ ht (by omega)
  calc
    2 * A ^ 2 * (R / t ^ a) ^ 3 = (2 * A ^ 2 * R ^ 3) / t ^ (a * 3) := by
      rw [div_pow, ← pow_mul, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos ht0 _) hPow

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

/-- Local weighted bulk moments of a profile `u` and the `3/2` trace modulus at its centre value
`z` give the `p`-th moment of the weight `w` under `|z|²`. At level `t` the argument uses the
ball of radius `R / t ^ a`; the bulk moment of order `q` must satisfy
`a * (2k+3) + (p+1) ≤ 2q` and `p + 1 ≤ 3a`. -/
theorem traceMoment {k : ℕ} {S : Lattice} {n : ℕ}
    (w : ColumnIndex n → ℝ) (hw : Measurable w) (hOne : ∀ p, 1 ≤ w p)
    {W : ℝ} (hW : ∀ p, w p ≤ W) {a p q : ℕ} (hq : a * (2 * k + 3) + (p + 1) ≤ 2 * q)
    (ha : p + 1 ≤ 3 * a) (u : PartialWaveSpace k → ColumnSpace S n)
    (z : ColumnSpace S n) {R A B : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : MemLp u 2 (volume.restrict (ball 0 R)))
    (hTrace : ∀ᵐ X ∂((volume : Measure (PartialWaveSpace k)).restrict (ball 0 R)),
      ‖u X - z‖ ≤ A * ‖X‖ ^ (3 / 2 : ℝ))
    (hMass : (∫⁻ X in ball (0 : PartialWaveSpace k) R,
      ‖spectatorMul S n (fun x => w x ^ q) (u X)‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    let V := (volume : Measure (PartialWaveSpace k)).real (ball 0 1)
    let K := 2 * B / (V * R ^ (2 * k + 3)) + 2 * A ^ 2 * R ^ 3
    (∫⁻ x, ENNReal.ofReal (w x ^ p) ∂((columnMeasure S n).withDensity fun x => ‖z x‖ₑ ^ 2)) ≤
      ENNReal.ofReal (2 * 2 ^ p * K) := by
  intro V K
  let d := 2 * k + 3
  let h := p + 1
  let μ := columnMeasure S n
  let ν := μ.withDensity (fun x => ‖z x‖ₑ ^ 2)
  let T := spectatorMul S n (fun x => w x ^ q)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hw0 (x) : 0 ≤ w x := zero_le_one.trans (hOne x)
  have hwq (x) : |w x ^ q| ≤ W ^ q := by
    rw [abs_of_nonneg (pow_nonneg (hw0 x) _)]
    exact pow_le_pow_left₀ (hw0 x) (hW x) _
  have hTail (j : ℕ) : ν {x | (2 : ℝ) ^ j ≤ w x} ≤ ENNReal.ofReal (K / ((2 : ℝ) ^ j) ^ h) := by
    let t : ℝ := 2 ^ j
    let s := R / t ^ a
    let F : Set (ColumnIndex n) := {x | t ≤ w x}
    let g := F.indicator (fun _ => (1 : ℝ))
    let P := spectatorMul S n g
    have ht : 1 ≤ t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hs : 0 < s := div_pos hR (pow_pos ht0 _)
    have hsR : s ≤ R := div_le_self hR.le (one_le_pow₀ ht)
    have hF : MeasurableSet F := measurableSet_le measurable_const hw
    have hg : Measurable g := measurable_const.indicator hF
    have hgB (x : ColumnIndex n) : |g x| ≤ 1 := by
      by_cases hx : x ∈ F <;> simp [g, hx]
    have hPr : ‖P‖ ≤ 1 := norm_spectatorMul_le hg zero_le_one hgB
    have hNorm (v : ColumnSpace S n) : ‖P v‖ₑ ^ 2 = ∫⁻ x in F, ‖v x‖ₑ ^ 2 ∂μ := by
      rw [enorm_sq_spectatorMul _ hg hgB, ← lintegral_indicator hF]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ F <;> simp [g, hx]
    have hWeight (v : ColumnSpace S n) :
        ENNReal.ofReal (t ^ (2 * q)) * ‖P v‖ₑ ^ 2 ≤ ‖T v‖ₑ ^ 2 := by
      rw [hNorm, ← lintegral_const_mul _ ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2),
        ← lintegral_indicator hF, enorm_sq_spectatorMul _ (hw.pow_const q) hwq]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ F
      · rw [indicator_of_mem hx]
        change ENNReal.ofReal (t ^ (2 * q)) * ‖v x‖ₑ ^ 2 ≤ ENNReal.ofReal ((w x ^ q) ^ 2) * ‖v x‖ₑ ^ 2
        have hPow : (w x ^ q) ^ 2 = w x ^ (2 * q) := by rw [← pow_mul, mul_comm q 2]
        rw [hPow]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht0.le hx _)) le_rfl
      · simp [hx]
    let vol := (volume : Measure (PartialWaveSpace k))
    let B_s := ball (0 : PartialWaveSpace k) s
    have hSub : vol.restrict B_s ≤ vol.restrict (ball 0 R) :=
      Measure.restrict_mono (ball_subset_ball hsR) le_rfl
    have hu_s := hu.mono_measure hSub
    have huP : MemLp (fun X => P (u X)) 2 (vol.restrict B_s) := P.comp_memLp' hu_s
    have hWeighted : ENNReal.ofReal (t ^ (2 * q)) *
        (∫⁻ X in B_s, ‖P (u X)‖ₑ ^ 2 ∂vol) ≤ ENNReal.ofReal B := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono fun X => hWeight (u X)).trans ?_
      exact (lintegral_mono_set (ball_subset_ball hsR)).trans hMass
    have hI : (∫ X in B_s, ‖P (u X)‖ ^ 2 ∂vol) ≤ B / t ^ (2 * q) := by
      have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hWeighted
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht0.le _),
        ENNReal.toReal_ofReal hB] at hReal
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        (huP.aestronglyMeasurable.norm.pow 2)]
      simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact (le_div_iff₀ (pow_pos ht0 _)).mpr (by simpa only [mul_comm] using hReal)
    have hVolume : vol.real B_s = V * s ^ d := by
      have hDim : Module.finrank ℝ (PartialWaveSpace k) = d := by simp [PartialWaveSpace, d]
      rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hs, hDim, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hs.le _), mul_comm]
      rfl
    have hAvg := projected_trace_sq_le_average z hA hs P hPr hu_s (hTrace.filter_mono (ae_mono hSub))
    rw [hVolume] at hAvg
    have hProjection : ‖P z‖ ^ 2 ≤ K / t ^ h := by
      refine hAvg.trans ((add_le_add ?_ le_rfl).trans (trace_tail_factor ht hR hV hB hq ha))
      gcongr
    change ν F ≤ ENNReal.ofReal (K / t ^ h)
    rw [withDensity_apply _ hF, ← hNorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hProjection
  exact dyadic_tail_of_real_bound ν hw hOne p hK hTail

/-- The translated count clause of Statement (2) follows from the slim jet. -/
theorem oneHole_uniform_trace_count_moments_of_slim_jet (hJet : oneHole_trace_jet_statement) :
    oneHole_uniform_trace_count_moments_statement := by
  intro Λ M c ρ_c Z δ hc hδ k r_window _ m
  obtain ⟨r_lift, C_K, _, _, L_jet, hr, _, _, _, _, hData⟩ := hJet M c ρ_c Z δ hc hδ k
  obtain ⟨A₀, hA₀, hReadout⟩ := oneHole_column_trace_of_radial_jet k
  let A := Real.sqrt (A₀ * C_K)
  let R := min (r_lift / 2) (oneHolePhysRadius Λ δ)
  have hR : 0 < R := lt_min (by linarith) (oneHolePhysRadius_pos Λ hδ)
  have hRlift : R < r_lift := (min_le_left _ _).trans_lt (by linarith)
  let p := 2 * m
  let h := p + 1
  let d := 2 * k + 3
  let q := h * d + h
  obtain ⟨B, L_mass, hB, hMass⟩ := oneHole_weighted_lift_mass_bound M c hc.charge_nonneg hδ
    hR (min_le_right _ _) k r_window q
  let V := (volume : Measure (PartialWaveSpace k)).real (ball 0 1)
  let K := 2 * B / (V * R ^ d) + 2 * A ^ 2 * R ^ 3
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hConstant : 0 ≤ 2 * (2 : ℝ) ^ p * K := by dsimp only [K]; positivity
  refine ⟨2 * 2 ^ p * K, max L_jet L_mass, hConstant, ?_⟩
  intro l hl hL E a y S n z
  obtain ⟨_, _, _, J, hJ, hRadial, hProfile, hZero, hNorm, _⟩ :=
    hData l hl ((le_max_left _ _).trans hL) E a
  let u := oneHoleMaskedLiftedProfile E c Z δ k a
  let μ := (volume : Measure (PartialWaveSpace k)).restrict (ball 0 R)
  have hProfileR : J [] =ᵐ[μ] u := by
    filter_upwards [ae_restrict_of_ae hProfile, ae_restrict_mem measurableSet_ball] with X hX hIn
    exact hX (ball_subset_ball hRlift.le hIn)
  have hLp : MemLp u 2 μ := MemLp.ae_eq hProfileR ((hJ.memLp [] (by simp)).mono_measure
    Measure.restrict_le_self)
  have hPoint := (hReadout E c hc.charge_nonneg hδ a J r_lift R C_K hRlift
    hJ hRadial hProfile hZero hNorm).1
  obtain ⟨hCont, hRep⟩ := sobolevEmbed_continuous_ae hJ (show 2 * k + 3 < 2 * (k + 4) by omega)
  have hLocal : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r_lift →
      u X = hilbertRep (J []) X := by
    filter_upwards [hProfile, hRep] with X hX hY hIn
    exact (hX hIn).symm.trans hY.symm
  have hAgreement := hilbertRep_eqOn_of_continuousOn isOpen_ball hCont.continuousOn hLocal
  have hTrace : ∀ᵐ X ∂μ, ‖u X - z‖ ≤ A * ‖X‖ ^ (3 / 2 : ℝ) := by
    filter_upwards [hProfileR, ae_restrict_of_ae hRep, ae_restrict_mem measurableSet_ball]
      with X hX hY hIn
    rw [← hX, ← hY, ← hAgreement (ball_subset_ball hRlift.le hIn)]
    exact hPoint X (ball_subset_closedBall hIn)
  let w := traceCountWeight S y r_window (n := n)
  have hBounds (x : ColumnIndex n) := traceCountWeight_bounds S y r_window x
  have hw0 (x : ColumnIndex n) : 0 ≤ w x := zero_le_one.trans (hBounds x).1
  have hMoment := traceMoment w (measurable_traceCountWeight S y r_window n)
    (fun x => (hBounds x).1) (fun x => (hBounds x).2) (a := h) (p := p) (q := q)
    (by dsimp only [q, d, h]; omega) (by dsimp only [h]; omega) u z hR hA hB hLp hTrace (hMass l hl ((le_max_right _ _).trans hL) E a y)
  have hInt : (∫ x, w x ^ p * ‖z x‖ ^ 2 ∂columnMeasure S n) =
      (∫⁻ x, ENNReal.ofReal (w x ^ p)
        ∂((columnMeasure S n).withDensity fun x => ‖z x‖ₑ ^ 2)).toReal := by
    rw [lintegral_withDensity_eq_lintegral_mul _
        ((Lp.stronglyMeasurable z).measurable.eNorm.pow_const 2)
        ((measurable_traceCountWeight S y r_window n).pow_const p).ennreal_ofReal,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => mul_nonneg (pow_nonneg (hw0 x) _) (sq_nonneg _))
        ((((measurable_traceCountWeight S y r_window n).pow_const p).mul
          ((Lp.stronglyMeasurable z).measurable.norm.pow_const 2)).aestronglyMeasurable)]
    congr 1
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (pow_nonneg (hw0 x) _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, mul_comm]
    rfl
  change (∫ x, w x ^ p * ‖z x‖ ^ 2 ∂columnMeasure S n) ≤ _
  rw [hInt]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMoment).trans_eq
    (ENNReal.toReal_ofReal hConstant)

/-- Statement (2) reduces to the slim jet, global residual and restored field moment. -/
theorem oneHole_lifted_regularity_and_residual_of_slim_jet_and_physical_estimates
    (hJet : oneHole_trace_jet_statement)
    (hRes : oneHole_uniform_trace_residual_statement)
    (hField : oneHole_uniform_trace_field_moment_statement) :
    oneHole_lifted_regularity_and_residual_statement :=
  oneHole_lifted_regularity_and_residual_of_trace_estimates hJet hRes hField
    (oneHole_uniform_trace_count_moments_of_slim_jet hJet)

end ThermalCrystals.Ground
