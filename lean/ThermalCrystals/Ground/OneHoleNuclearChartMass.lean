import ThermalCrystals.Ground.OneHoleNuclearHoleJet
import ThermalCrystals.Ground.OneHoleNuclearTraceInputs

/-!
# Order-zero count cost of the off-centre slice jet

The `√n` in `singleSelection` is paid by summing the possible promoted spectators. On the
chart, `1 + N_rest = N_total`. Thus the order-zero weighted mass is precisely the second
local count moment, without an extra volume-dependent factor `n`.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private oneHoleNuclear_count_integrable from ThermalCrystals.Ground.OneHoleNuclearTraceInputs

private theorem oneHoleNuclear_lp_eNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
  have hf := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have h := norm_sq_toLp (Lp.memLp u)
  rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable u)] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h, ENNReal.ofReal_toReal hf.ne]

/-- The weighted zero-order slice energy on the projected chart is the full-column second
count moment. No residual hypothesis is needed for the order-zero term. -/
theorem oneHoleNuclear_chart_mass_eq_count_sq (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (c : Phys) (r : ℝ) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ q ∂columnMeasure S n,
      ‖v (spectatorPermIndex π q)‖ = ‖v q‖) :
    (∫⁻ θ in radialCoreBall S c r, ‖nuclearRestCountMul S m c r (singleSelection S hn v θ)‖ₑ ^ 2
      ∂cellMeasure S) =
    ∫⁻ q, (ENNReal.ofReal (taggedCount (radialCoreBall S c r) q.2.2)) ^ 2 * ‖v q‖ₑ ^ 2
      ∂columnMeasure S n := by
  classical
  let U := radialCoreBall S c r
  let χ : Cell → ℝ≥0∞ := U.indicator (fun _ => 1)
  let F (i : Fin n) (q : ColumnIndex n) : ℝ≥0∞ :=
    χ ((q.2.2 i).1) * ENNReal.ofReal (taggedCount U q.2.2) * ‖v q‖ₑ ^ 2
  have hU : MeasurableSet U := measurableSet_radialCoreBall S c r
  have hχ : Measurable χ := measurable_const.indicator hU
  have hF (i : Fin n) : Measurable (F i) :=
    ((hχ.comp (measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_taggedCount hU).comp
        (measurable_snd.comp measurable_snd)))).mul ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2)
  have hcast (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (s ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, ENNReal.ofReal_pow hs]
  have hsq_n : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [hcast _ (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hpoint : ∀ᵐ θ ∂cellMeasure S,
      U.indicator (fun y => ‖nuclearRestCountMul S m c r (singleSelection S hn v y)‖ₑ ^ 2) θ =
        ∫⁻ p, (n : ℝ≥0∞) * F (tagSlot hn) (singleSelectionMap hn (θ, p)) ∂columnMeasure' S m := by
    filter_upwards [ae_memLp_singleSelectionFun S hn v] with θ hmem
    have hslot (p : ColumnIndex' m) : ((singleSelectionMap hn (θ, p)).2.2 (tagSlot hn)).1 = θ := by
      simp only [singleSelectionMap, tagJoin_tagSlot]
    by_cases hθ : θ ∈ U
    · rw [Set.indicator_of_mem hθ, oneHoleNuclear_lp_eNorm_sq]
      refine lintegral_congr_ae ?_
      filter_upwards [nuclearRestCountMul_coe S m c r (singleSelection S hn v θ),
        coeFn_curryL2 hmem] with p hp hsel
      have hvp : singleSelection S hn v θ p = singleSelectionFun S hn v θ p := hsel
      rw [hp, hvp, eNorm_mul, mul_pow,
        hcast _ ((one_le_nuclearRestCountSymbol S m c r p).trans' zero_le_one),
        oneHoleNuclear_restWeight_sq_eq_count hn c r hθ, singleSelectionFun, eNorm_mul, mul_pow, hsq_n]
      simp only [F, χ, hslot, Set.indicator_of_mem hθ, one_mul]
      ac_rfl
    · rw [Set.indicator_of_notMem hθ]
      have hzero (p : ColumnIndex' m) :
          (n : ℝ≥0∞) * F (tagSlot hn) (singleSelectionMap hn (θ, p)) = 0 := by
        simp [F, χ, hslot, Set.indicator_of_notMem hθ]
      simp only [hzero, lintegral_zero]
  have hsum_count (q : Fin n → Cell × Fin 2) : taggedCount U q =
      ∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (q i).1 := by
    simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]
  have hsum_χ (q : Fin n → Cell × Fin 2) : (∑ i : Fin n, χ (q i).1) =
      ENNReal.ofReal (taggedCount U q) := by
    rw [hsum_count, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (q i).1 ∈ U
    · simp [χ, Set.indicator_of_mem hi]
    · simp [χ, Set.indicator_of_notMem hi]
  have heach (i : Fin n) : (∫⁻ q, F i q ∂columnMeasure S n) =
      ∫⁻ q, F (tagSlot hn) q ∂columnMeasure S n := by
    let π := Equiv.swap i (tagSlot hn)
    have hπ : π i = tagSlot hn := Equiv.swap_apply_left _ _
    rw [← (measurePreserving_spectatorPermIndex S π).lintegral_comp (hF i)]
    refine lintegral_congr_ae ?_
    filter_upwards [hsym π] with q hq
    have hc : taggedCount U (q.2.2 ∘ π) = taggedCount U q.2.2 := by
      rw [hsum_count, hsum_count]
      exact Equiv.sum_comp π (fun j => U.indicator (fun _ => (1 : ℝ)) (q.2.2 j).1)
    change ‖v (q.1, q.2.1, q.2.2 ∘ π)‖ = ‖v q‖ at hq
    simp only [F, spectatorPermIndex, Function.comp_apply, hπ, hc, ← ofReal_norm, hq]
  calc
    _ = (n : ℝ≥0∞) * ∫⁻ q, F (tagSlot hn) q ∂columnMeasure S n := by
      rw [← lintegral_indicator hU, lintegral_congr_ae hpoint]
      have hG : Measurable (fun q : ColumnIndex n => (n : ℝ≥0∞) * F (tagSlot hn) q) :=
        measurable_const.mul (hF _)
      exact (lintegral_singleSelectionMap S hn hG).trans (lintegral_const_mul _ (hF _))
    _ = ∑ i : Fin n, ∫⁻ q, F i q ∂columnMeasure S n := by
      simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫⁻ q, (ENNReal.ofReal (taggedCount U q.2.2)) ^ 2 * ‖v q‖ₑ ^ 2 ∂columnMeasure S n := by
      rw [← lintegral_finsetSum _ (fun i _ => hF i)]
      refine lintegral_congr fun q => ?_
      simp only [F, ← Finset.sum_mul, hsum_χ, pow_two]

private theorem oneHoleNuclear_projected_chart_lintegral (S : Lattice) (c : Phys) {r : ℝ}
    (hr : 0 ≤ r) (hfit : Transport.ChartFits S r) {f : Cell → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ in radialCoreBall S c r, f θ ∂cellMeasure S) =
      ∫⁻ x in closedBall c r, f (Transport.cellPoint S x) ∂(volume : Measure Phys) := by
  let g : Phys → ℝ≥0∞ := (closedBall c r).indicator (f ∘ Transport.cellPoint S)
  have hg : Measurable g := (hf.comp (Transport.measurable_cellPoint S)).indicator measurableSet_closedBall
  have hchart := measurePreserving_hardyChartPosition S (Transport.centredChart S c)
  rw [← lintegral_indicator (measurableSet_radialCoreBall S c r)]
  have heq (θ : Cell) : (radialCoreBall S c r).indicator f θ = g (Transport.chartPoint S c θ) := by
    have hiff : θ ∈ radialCoreBall S c r ↔ Transport.chartPoint S c θ ∈ closedBall c r := by
      rw [Transport.mem_radialCoreBall_iff_chartPoint hfit le_rfl c θ, mem_closedBall_iff_norm]
    by_cases hθ : θ ∈ radialCoreBall S c r
    · rw [Set.indicator_of_mem hθ, show g = (closedBall c r).indicator
        (f ∘ Transport.cellPoint S) from rfl, Set.indicator_of_mem (hiff.mp hθ),
        Function.comp_apply, Transport.cellPoint_chartPoint]
    · rw [Set.indicator_of_notMem hθ, show g = (closedBall c r).indicator
        (f ∘ Transport.cellPoint S) from rfl, Set.indicator_of_notMem (mt hiff.mpr hθ)]
  simp_rw [heq]
  change (∫⁻ θ, g (hardyChartPosition S (Transport.centredChart S c) θ) ∂cellMeasure S) = _
  rw [hchart.lintegral_comp hg]
  dsimp only [g]
  rw [lintegral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall]
  have hsub : closedBall c r ⊆ hardyChartRegion S (Transport.centredChart S c) :=
    (closedBall_subset_closedBall (by linarith)).trans (Transport.closedBall_subset_chartRegion hfit c)
  rw [inter_eq_left.mpr hsub]
  rfl

/-- In a fitting physical chart the order-zero weighted energy is the same count moment,
with physical volume on the left. In particular no spectator-count or cell-volume factor
is lost when passing from the torus to the frozen chart. -/
theorem oneHoleNuclear_physical_chart_mass_eq_count_sq (S : Lattice) {n m : ℕ}
    (hn : n = m + 1) (c : Phys) {r : ℝ} (hr : 0 ≤ r) (hfit : Transport.ChartFits S r)
    (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ q ∂columnMeasure S n,
      ‖v (spectatorPermIndex π q)‖ = ‖v q‖) :
    (∫⁻ x in closedBall c r,
      ‖nuclearRestCountMul S m c r (singleSelection S hn v (Transport.cellPoint S x))‖ₑ ^ 2
      ∂(volume : Measure Phys)) =
    ∫⁻ q, (ENNReal.ofReal (taggedCount (radialCoreBall S c r) q.2.2)) ^ 2 * ‖v q‖ₑ ^ 2
      ∂columnMeasure S n := by
  have hmeas : StronglyMeasurable (Function.uncurry (singleSelectionFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_singleSelectionMap hn))
  have hsel : StronglyMeasurable (singleSelection S hn v) := stronglyMeasurable_curryL2 hmeas
  have hmf : Measurable (fun θ => ‖nuclearRestCountMul S m c r (singleSelection S hn v θ)‖ₑ ^ 2) :=
    ((nuclearRestCountMul S m c r).continuous.comp_stronglyMeasurable hsel).eNorm.pow_const 2
  exact (oneHoleNuclear_projected_chart_lintegral S c hr hfit hmf).symm.trans
    (oneHoleNuclear_chart_mass_eq_count_sq S hn c r v hsym)

/-- A real translated second count-moment budget pays the order-zero part of the physical
weighted jet for the actual masked harmonic trace. This does not use the residual. -/
theorem oneHoleNuclear_masked_physical_chart_mass_le {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c y : Phys) (Z δ : ℝ) (k : ℕ)
    (a : Fin (2 * k + 1)) (hn : spectators M l = (spectators M l - 1) + 1)
    {r C : ℝ} (hr : 0 ≤ r) (hfit : Transport.ChartFits (Λ.supercell l hl) r) :
    let S := Λ.supercell l hl
    let z := oneHoleMaskedTrace E c Z δ k a
    (∫ p, (1 + taggedCount (radialCoreBall S y r) p.2.2) ^ 2 * ‖z p‖ ^ 2
      ∂columnMeasure S (spectators M l)) ≤ C →
    (∫⁻ x in closedBall y r,
      ‖nuclearRestCountMul S (spectators M l - 1) y r
        (singleSelection S hn z (Transport.cellPoint S x))‖ₑ ^ 2 ∂(volume : Measure Phys)) ≤
      ENNReal.ofReal C := by
  intro S z hC
  let U := radialCoreBall S y r
  have hU : MeasurableSet U := measurableSet_radialCoreBall S y r
  have hsym : ∀ π : Equiv.Perm (Fin (spectators M l)), ∀ᵐ q ∂columnMeasure S (spectators M l),
      ‖z (spectatorPermIndex π q)‖ = ‖z q‖ :=
    columnSpectatorSymm_oneHoleMaskedTrace E c Z δ k a
  rw [oneHoleNuclear_physical_chart_mass_eq_count_sq S hn y hr hfit z hsym]
  have hi : Integrable (fun q : ColumnIndex (spectators M l) =>
      (1 + taggedCount U q.2.2) ^ 2 * ‖z q‖ ^ 2) (columnMeasure S (spectators M l)) :=
    oneHoleNuclear_count_integrable z hU 2
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q.2.2) ^ 2 * ‖z q‖ ^ 2)
        ∂columnMeasure S (spectators M l) := by
      apply lintegral_mono
      intro q
      change ENNReal.ofReal (taggedCount U q.2.2) ^ 2 * ‖z q‖ₑ ^ 2 ≤
        ENNReal.ofReal ((1 + taggedCount U q.2.2) ^ 2 * ‖z q‖ ^ 2)
      have hq := LocalBudget.taggedCount_nonneg U q.2.2
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by linarith : 0 ≤
        1 + taggedCount U q.2.2), ENNReal.ofReal_pow (norm_nonneg (z q)), ofReal_norm]
      exact mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith :
        taggedCount U q.2.2 ≤ 1 + taggedCount U q.2.2)) _) le_rfl
    _ = ENNReal.ofReal (∫ q, (1 + taggedCount U q.2.2) ^ 2 * ‖z q‖ ^ 2
        ∂columnMeasure S (spectators M l)) :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hC

end ThermalCrystals.Ground
