module

public import ThermalCrystals.Ground.OneHoleNuclearJetRegularity
public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.L2Norm

/-! The order-zero count-weighted selected spectator mass is controlled by the second local count
moment. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

private theorem oneHoleNuclear_count_integrable {S : Lattice} {n : ℕ}
    (v : ColumnSpace S n) {U : Set Cell} (hU : MeasurableSet U) (d : ℕ) :
    Integrable (fun p : ColumnIndex n => (1 + electronCount U p.2.2) ^ d * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
  have hm : Measurable fun p : ColumnIndex n => (1 + electronCount U p.2.2) ^ d :=
    (((measurable_electronCount hU).comp (measurable_snd.comp measurable_snd)).const_add
      1).pow_const d
  refine ((Lp.memLp v).norm.integrable_sq).bdd_mul (c := (1 + (n : ℝ)) ^ d)
    hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h₀ := electronCount_nonneg U p.2.2
  have h₁ := electronCount_le_card U p.2.2
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- On the chart ball, the squared remaining-spectator count multiplier equals the total spectator
count in that ball. -/
theorem oneHoleNuclear_restWeight_sq_eq_count {S : Lattice} {n m : ℕ} (hn : n = m + 1)
    (c : Phys) (r : ℝ) {θ : Cell} (hθ : θ ∈ torusBall S c r) (p : TwoColumnIndex m) :
    nuclearRestCountSymbol S m c r p ^ 2 =
      electronCount (torusBall S c r) (holdOneMore hn (θ, p)).2.2 := by
  classical
  let U := torusBall S c r
  let f : Cell → ℝ := U.indicator (fun _ => 1)
  have hf (x : Cell) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hcount {N : ℕ} (q : Fin N → Cell × Fin 2) :
      electronCount U q = ∑ i : Fin N, f (q i).1 := by
    simp [electronCount, f, Set.indicator, Finset.sum_boole]
  have hfirst : f θ = 1 := Set.indicator_of_mem hθ _
  rw [nuclearRestCountSymbol, Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
    hf (p.2.2.2 i).1)), hcount]
  subst n
  rw [Fin.sum_univ_succ]
  simp only [holdOneMore, tagJoin_apply, Fin.cast_refl, id_eq, Fin.cons_zero,
    Fin.cons_succ, hfirst]

/-- The weighted zero-order selected spectator energy on the projected chart equals the full-column
second count moment. -/
theorem oneHoleNuclear_chart_mass_eq_count_sq (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (c : Phys) (r : ℝ) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ q ∂columnMeasure S n,
      ‖v (spectatorPermIndex π q)‖ = ‖v q‖) :
    (∫⁻ θ in torusBall S c r, ‖nuclearRestCountMul S m c r (holdOneMoreL2 S hn v θ)‖ₑ ^ 2
      ∂cellMeasure S) =
    ∫⁻ q, (ENNReal.ofReal (electronCount (torusBall S c r) q.2.2)) ^ 2 * ‖v q‖ₑ ^ 2
      ∂columnMeasure S n := by
  classical
  let U := torusBall S c r
  let χ : Cell → ℝ≥0∞ := U.indicator (fun _ => 1)
  let F (i : Fin n) (q : ColumnIndex n) : ℝ≥0∞ :=
    χ ((q.2.2 i).1) * ENNReal.ofReal (electronCount U q.2.2) * ‖v q‖ₑ ^ 2
  have hU : MeasurableSet U := measurableSet_radialCoreBall S c r
  have hχ : Measurable χ := measurable_const.indicator hU
  have hF (i : Fin n) : Measurable (F i) :=
    ((hχ.comp (measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_electronCount hU).comp
        (measurable_snd.comp measurable_snd)))).mul
          ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2)
  have hcast (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (s ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, ENNReal.ofReal_pow hs]
  have hsq_n : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [hcast _ (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hpoint : ∀ᵐ θ ∂cellMeasure S,
      U.indicator (fun y => ‖nuclearRestCountMul S m c r (holdOneMoreL2 S hn v y)‖ₑ ^ 2) θ =
        ∫⁻ p, (n : ℝ≥0∞) * F (tagIndex hn) (holdOneMore hn (θ, p)) ∂twoTagColumnMeasure S m := by
    filter_upwards [ae_memLp_holdOneMoreFun S hn v] with θ hmem
    have hslot (p : TwoColumnIndex m) : ((holdOneMore hn (θ, p)).2.2 (tagIndex hn)).1 = θ := by
      simp only [holdOneMore, tagJoin_tagIndex]
    by_cases hθ : θ ∈ U
    · rw [Set.indicator_of_mem hθ, enorm_sq_Lp]
      refine lintegral_congr_ae ?_
      filter_upwards [nuclearRestCountMul_coe S m c r (holdOneMoreL2 S hn v θ),
        coeFn_curryL2 hmem] with p hp hsel
      have hvp : holdOneMoreL2 S hn v θ p = holdOneMoreFun S hn v θ p := hsel
      rw [hp, hvp, eNorm_mul, mul_pow,
        hcast _ ((one_le_nuclearRestCountSymbol S m c r p).trans' zero_le_one),
        oneHoleNuclear_restWeight_sq_eq_count hn c r hθ, holdOneMoreFun, eNorm_mul,
        mul_pow, hsq_n]
      simp only [F, χ, hslot, Set.indicator_of_mem hθ, one_mul]
      ac_rfl
    · rw [Set.indicator_of_notMem hθ]
      have hzero (p : TwoColumnIndex m) :
          (n : ℝ≥0∞) * F (tagIndex hn) (holdOneMore hn (θ, p)) = 0 := by
        simp [F, χ, hslot, Set.indicator_of_notMem hθ]
      simp only [hzero, lintegral_zero]
  have hsum_count (q : Fin n → Cell × Fin 2) : electronCount U q =
      ∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (q i).1 := by
    simp [electronCount, Set.indicator, Finset.sum_boole]
  have hsum_χ (q : Fin n → Cell × Fin 2) : (∑ i : Fin n, χ (q i).1) =
      ENNReal.ofReal (electronCount U q) := by
    rw [hsum_count, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (q i).1 ∈ U
    · simp [χ, Set.indicator_of_mem hi]
    · simp [χ, Set.indicator_of_notMem hi]
  have heach (i : Fin n) : (∫⁻ q, F i q ∂columnMeasure S n) =
      ∫⁻ q, F (tagIndex hn) q ∂columnMeasure S n := by
    let π := Equiv.swap i (tagIndex hn)
    have hπ : π i = tagIndex hn := Equiv.swap_apply_left _ _
    rw [← (measurePreserving_spectatorPermIndex S π).lintegral_comp (hF i)]
    refine lintegral_congr_ae ?_
    filter_upwards [hsym π] with q hq
    have hc : electronCount U (q.2.2 ∘ π) = electronCount U q.2.2 := by
      rw [hsum_count, hsum_count]
      exact Equiv.sum_comp π (fun j => U.indicator (fun _ => (1 : ℝ)) (q.2.2 j).1)
    change ‖v (q.1, q.2.1, q.2.2 ∘ π)‖ = ‖v q‖ at hq
    simp only [F, spectatorPermIndex, Function.comp_apply, hπ, hc, ← ofReal_norm, hq]
  calc
    _ = (n : ℝ≥0∞) * ∫⁻ q, F (tagIndex hn) q ∂columnMeasure S n := by
      rw [← lintegral_indicator hU, lintegral_congr_ae hpoint]
      have hG : Measurable (fun q : ColumnIndex n => (n : ℝ≥0∞) * F (tagIndex hn) q) :=
        measurable_const.mul (hF _)
      exact (lintegral_holdOneMore S hn hG).trans (lintegral_const_mul _ (hF _))
    _ = ∑ i : Fin n, ∫⁻ q, F i q ∂columnMeasure S n := by
      simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫⁻ q, (ENNReal.ofReal (electronCount U q.2.2)) ^ 2 * ‖v q‖ₑ ^ 2 ∂columnMeasure S n := by
      rw [← lintegral_finsetSum _ (fun i _ => hF i)]
      refine lintegral_congr fun q => ?_
      simp only [F, ← Finset.sum_mul, hsum_χ, pow_two]

theorem oneHoleNuclear_projected_chart_lintegral (S : Lattice) (c : Phys) {r : ℝ}
    (hr : 0 ≤ r) (hfit : Transport.ChartFits S r) {f : Cell → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ in torusBall S c r, f θ ∂cellMeasure S) =
      ∫⁻ x in closedBall c r, f (reducePosition S x) ∂(volume : Measure Phys) := by
  let g : Phys → ℝ≥0∞ := (closedBall c r).indicator (f ∘ reducePosition S)
  have hg : Measurable g :=
    (hf.comp (Transport.measurable_reducePosition S)).indicator measurableSet_closedBall
  have hchart := measurePreserving_hardyChartPosition S (Transport.centredChart S c)
  rw [← lintegral_indicator (measurableSet_radialCoreBall S c r)]
  have heq (θ : Cell) : (torusBall S c r).indicator f θ = g (Transport.chartPoint S c θ) := by
    have hiff : θ ∈ torusBall S c r ↔ Transport.chartPoint S c θ ∈ closedBall c r := by
      rw [Transport.mem_radialCoreBall_iff_chartPoint hfit le_rfl c θ, mem_closedBall_iff_norm]
    by_cases hθ : θ ∈ torusBall S c r
    · rw [Set.indicator_of_mem hθ, show g = (closedBall c r).indicator
        (f ∘ reducePosition S) from rfl, Set.indicator_of_mem (hiff.mp hθ),
        Function.comp_apply, Transport.reducePosition_chartPoint]
    · rw [Set.indicator_of_notMem hθ, show g = (closedBall c r).indicator
        (f ∘ reducePosition S) from rfl, Set.indicator_of_notMem (mt hiff.mpr hθ)]
  simp_rw [heq]
  change (∫⁻ θ, g (chartLift S (Transport.centredChart S c) θ) ∂cellMeasure S) = _
  rw [hchart.lintegral_comp hg]
  dsimp only [g]
  rw [lintegral_indicator measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall]
  have hsub : closedBall c r ⊆ hardyChartRegion S (Transport.centredChart S c) :=
    (closedBall_subset_closedBall (by linarith)).trans
      (Transport.closedBall_subset_chartRegion hfit c)
  rw [inter_eq_left.mpr hsub]
  rfl

/-- In a fitting physical chart the integral in physical volume equals the projected weighted count
moment. -/
theorem oneHoleNuclear_chart_mass_eq_scaled_count_sq (S : Lattice) {n m : ℕ}
    (hn : n = m + 1) (c : Phys) {r : ℝ} (hr : 0 ≤ r) (hfit : Transport.ChartFits S r)
    (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ q ∂columnMeasure S n,
      ‖v (spectatorPermIndex π q)‖ = ‖v q‖) :
    (∫⁻ x in closedBall c r,
      ‖nuclearRestCountMul S m c r (holdOneMoreL2 S hn v (reducePosition S x))‖ₑ ^ 2
      ∂(volume : Measure Phys)) =
    ∫⁻ q, (ENNReal.ofReal (electronCount (torusBall S c r) q.2.2)) ^ 2 * ‖v q‖ₑ ^ 2
      ∂columnMeasure S n := by
  have hmeas : StronglyMeasurable (Function.uncurry (holdOneMoreFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_holdOneMore hn))
  have hsel : StronglyMeasurable (holdOneMoreL2 S hn v) := stronglyMeasurable_curryL2 hmeas
  have hmf : Measurable (fun θ => ‖nuclearRestCountMul S m c r (holdOneMoreL2 S hn v θ)‖ₑ ^ 2) :=
    ((nuclearRestCountMul S m c r).continuous.comp_stronglyMeasurable hsel).eNorm.pow_const 2
  exact (oneHoleNuclear_projected_chart_lintegral S c hr hfit hmf).symm.trans
    (oneHoleNuclear_chart_mass_eq_count_sq S hn c r v hsym)

/-- A translated second count moment bounds the order-zero weighted jet of the masked harmonic
trace. -/
theorem oneHoleNuclear_masked_chart_mass_le {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c y : Phys) (Z δ : ℝ) (k : ℕ)
    (a : Fin (2 * k + 1)) (hn : spectators M l = (spectators M l - 1) + 1)
    {r C : ℝ} (hr : 0 ≤ r) (hfit : Transport.ChartFits (Λ.supercell l hl) r) :
    let S := Λ.supercell l hl
    let z := oneHoleMaskedTrace E c Z δ k a
    (∫ p, (1 + electronCount (torusBall S y r) p.2.2) ^ 2 * ‖z p‖ ^ 2
      ∂columnMeasure S (spectators M l)) ≤ C →
    (∫⁻ x in closedBall y r,
      ‖nuclearRestCountMul S (spectators M l - 1) y r
        (holdOneMoreL2 S hn z (reducePosition S x))‖ₑ ^ 2 ∂(volume : Measure Phys)) ≤
      ENNReal.ofReal C := by
  intro S z hC
  let U := torusBall S y r
  have hU : MeasurableSet U := measurableSet_radialCoreBall S y r
  have hsym : ∀ π : Equiv.Perm (Fin (spectators M l)), ∀ᵐ q ∂columnMeasure S (spectators M l),
      ‖z (spectatorPermIndex π q)‖ = ‖z q‖ :=
    columnNormSymm_oneHoleMaskedTrace E c Z δ k a
  rw [oneHoleNuclear_chart_mass_eq_scaled_count_sq S hn y hr hfit z hsym]
  have hi : Integrable (fun q : ColumnIndex (spectators M l) =>
      (1 + electronCount U q.2.2) ^ 2 * ‖z q‖ ^ 2) (columnMeasure S (spectators M l)) :=
    oneHoleNuclear_count_integrable z hU 2
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal ((1 + electronCount U q.2.2) ^ 2 * ‖z q‖ ^ 2)
        ∂columnMeasure S (spectators M l) := by
      apply lintegral_mono
      intro q
      change ENNReal.ofReal (electronCount U q.2.2) ^ 2 * ‖z q‖ₑ ^ 2 ≤
        ENNReal.ofReal ((1 + electronCount U q.2.2) ^ 2 * ‖z q‖ ^ 2)
      have hq := electronCount_nonneg U q.2.2
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by linarith : 0 ≤
        1 + electronCount U q.2.2), ENNReal.ofReal_pow (norm_nonneg (z q)), ofReal_norm]
      exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith :
        electronCount U q.2.2 ≤ 1 + electronCount U q.2.2)) _) le_rfl
    _ = ENNReal.ofReal (∫ q, (1 + electronCount U q.2.2) ^ 2 * ‖z q‖ ^ 2
        ∂columnMeasure S (spectators M l)) :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hC

end ThermalCrystals.Ground
