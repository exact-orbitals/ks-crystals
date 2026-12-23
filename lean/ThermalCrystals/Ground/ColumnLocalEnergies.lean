module

public import ThermalCrystals.Ground.ChartSourceField
public import ThermalCrystals.Ground.ColumnLawIntegrals
public import ThermalCrystals.Ground.OneHoleResidualAnnularPatch
public import ThermalCrystals.CellCoordinates

/-! # Local energies of a column

Let a column have weighted kinetic energy and second count moments bounded on patches of a
fixed radius, uniformly in the centre. Then its kinetic energy, its integrated squared count,
its short pair energy and its count on a ball of radius `2 * D` are at most a constant times
`1 + D ^ 3`. The pair energy is bounded by Hardy's inequality. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport LocalEnergy RadialCountCutoff Crowding
open Spectator TaggedHessian ShellExcision

/-! ## The number of balls in a cover -/

/-- The constant in the bound `grid_card_le_of_nonneg` for the number of points of a grid. -/
def polyGridConst (h r₀ : ℝ) : ℝ :=
  4 * (max (4 / h) (2 * r₀ / h + 3)) ^ 3

theorem polyGridConst_nonneg {h : ℝ} (hh : 0 < h) (r₀ : ℝ) :
    0 ≤ polyGridConst h r₀ := by
  have hM : 0 ≤ max (4 / h) (2 * r₀ / h + 3) :=
    le_trans (by positivity) (le_max_left _ _)
  unfold polyGridConst
  positivity

/-- A cubic grid of spacing `h` that covers a ball of radius `2 D + r₀` has at most a constant times
`1 + D ^ 3` points. -/
theorem grid_card_le_of_nonneg {h r₀ D : ℝ} (hh : 0 < h) (hr₀ : 0 ≤ r₀) (hD : 0 ≤ D) :
    (Fintype.card (Fin 3 → Fin (2 * ⌈(2 * D + r₀) / h⌉₊ + 1)) : ℝ) ≤
      polyGridConst h r₀ * (1 + D ^ 3) := by
  have hR : 0 ≤ (2 * D + r₀) / h := div_nonneg (by linarith) hh.le
  have hceil : (⌈(2 * D + r₀) / h⌉₊ : ℝ) < (2 * D + r₀) / h + 1 := Nat.ceil_lt_add_one hR
  let M : ℝ := max (4 / h) (2 * r₀ / h + 3)
  have hM1 : 4 / h ≤ M := le_max_left _ _
  have hM2 : 2 * r₀ / h + 3 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans (by positivity) hM1
  have hside : ((2 * ⌈(2 * D + r₀) / h⌉₊ + 1 : ℕ) : ℝ) ≤ M * (1 + D) := by
    have h1 : ((2 * ⌈(2 * D + r₀) / h⌉₊ + 1 : ℕ) : ℝ) ≤
        2 * ((2 * D + r₀) / h + 1) + 1 := by
      push_cast
      linarith
    have h2 : 2 * ((2 * D + r₀) / h + 1) + 1 = (4 / h) * D + (2 * r₀ / h + 3) := by ring
    have h3 : (4 / h) * D + (2 * r₀ / h + 3) ≤ M * D + M :=
      add_le_add (mul_le_mul_of_nonneg_right hM1 hD) hM2
    calc ((2 * ⌈(2 * D + r₀) / h⌉₊ + 1 : ℕ) : ℝ)
        ≤ 2 * ((2 * D + r₀) / h + 1) + 1 := h1
      _ = (4 / h) * D + (2 * r₀ / h + 3) := h2
      _ ≤ M * D + M := h3
      _ = M * (1 + D) := by ring
  have hcube : (((2 * ⌈(2 * D + r₀) / h⌉₊ + 1 : ℕ) : ℝ) ^ 3) ≤ M ^ 3 * (1 + D) ^ 3 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hside 3).trans_eq ?_
    ring
  have hpoly := one_add_cube_le_four_mul_one_add_cube hD
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  calc (((2 * ⌈(2 * D + r₀) / h⌉₊ + 1 : ℕ) : ℝ) ^ 3)
      ≤ M ^ 3 * (1 + D) ^ 3 := hcube
    _ ≤ M ^ 3 * (4 * (1 + D ^ 3)) :=
        mul_le_mul_of_nonneg_left hpoly (pow_nonneg hM0 3)
    _ = polyGridConst h r₀ * (1 + D ^ 3) := by
        dsimp [polyGridConst, M]
        ring

/-! ## Expectations in the law of a column -/

/-- The expectation of a bounded nonnegative function of the spectators in the law of a column. -/
theorem lintegral_jetColumnLaw_eq_ofReal_columnIntegral {S : Lattice} {n : ℕ}
    (z : ColumnSpace S n) {f : SectorConfig n → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ q, 0 ≤ f q) {B : ℝ} (hf_bdd : ∀ q, f q ≤ B) :
    (∫⁻ q, ENNReal.ofReal (f q) ∂jetColumnLaw S z) =
      ENNReal.ofReal (∫ w, f w.2.2 * ‖z w‖ ^ 2 ∂columnMeasure S n) := by
  let μ_n := fermionConfigMeasure S n
  have hz_sq : Integrable (fun w : ColumnIndex n => ‖z w‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
  have hint_col : Integrable (fun w : ColumnIndex n => f w.2.2 * ‖z w‖ ^ 2)
      (columnMeasure S n) := by
    refine hz_sq.bdd_mul (c := B)
      (hf_meas.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn w.2.2)]
    exact hf_bdd w.2.2
  have hsum_col : HasSum
      (fun k => ∑ σ : Fin 2, ∫ q, f q * ‖columnSlice z k σ q‖ ^ 2 ∂μ_n)
      (∫ w, f w.2.2 * ‖z w‖ ^ 2 ∂columnMeasure S n) := by
    refine (hasSum_integral_columnSlices hint_col).congr_fun fun k =>
      Finset.sum_congr rfl fun σ _ => integral_congr_ae ?_
    filter_upwards [columnSlice_ae z k σ] with q hq
    rw [hq]
  rw [lintegral_jetColumnLaw_eq_tsum z hf_meas.ennreal_ofReal]
  have hslice_eq (k : ℕ) (σ : Fin 2) :
      (∫⁻ q, ENNReal.ofReal (‖columnSlice z k σ q‖ ^ 2) * ENNReal.ofReal (f q)
          ∂fermionConfigMeasure S n) =
        ENNReal.ofReal (∫ q, f q * ‖columnSlice z k σ q‖ ^ 2 ∂fermionConfigMeasure S n) := by
    let u := columnSlice z k σ
    have hu_sq : Integrable (fun q => ‖u q‖ ^ 2) μ_n :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
    have hint_u : Integrable (fun q => f q * ‖u q‖ ^ 2) μ_n := by
      refine hu_sq.bdd_mul (c := B) hf_meas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn q)]
      exact hf_bdd q
    rw [ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_of_all _ fun q => mul_nonneg (hf_nn q) (sq_nonneg _))]
    refine lintegral_congr fun q => ?_
    rw [ENNReal.ofReal_mul (hf_nn q), mul_comm]
  simp_rw [hslice_eq]
  have hsum_rew (k : ℕ) :
      (∑ σ : Fin 2, ENNReal.ofReal
          (∫ q, f q * ‖columnSlice z k σ q‖ ^ 2 ∂fermionConfigMeasure S n)) =
        ENNReal.ofReal
          (∑ σ : Fin 2, ∫ q, f q * ‖columnSlice z k σ q‖ ^ 2 ∂fermionConfigMeasure S n) :=
    (ENNReal.ofReal_sum_of_nonneg fun σ _ =>
      integral_nonneg fun q => mul_nonneg (hf_nn q) (sq_nonneg _)).symm
  simp_rw [hsum_rew]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => Finset.sum_nonneg fun σ _ =>
      integral_nonneg fun q => mul_nonneg (hf_nn q) (sq_nonneg _))
    hsum_col.summable, hsum_col.tsum_eq]

/-- A bound for a count moment of the column vector is a bound for the spectator law. -/
theorem lintegral_count_pow_le {S : Lattice} {n : ℕ} (z : ColumnSpace S n) {U : Set Cell}
    (hU : MeasurableSet U) (p : ℕ) {C : ℝ}
    (h : ∫ w, (1 + electronCount U w.2.2) ^ p * ‖z w‖ ^ 2 ∂columnMeasure S n ≤ C) :
    ∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) ^ p) ∂columnLaw S z ≤ ENNReal.ofReal C := by
  have hn (q : SectorConfig n) : 0 ≤ 1 + electronCount U q :=
    add_nonneg zero_le_one (electronCount_nonneg U q)
  change ∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) ^ p) ∂jetColumnLaw S z ≤ _
  rw [lintegral_jetColumnLaw_eq_ofReal_columnIntegral z
    (((measurable_electronCount hU).const_add 1).pow_const p) (fun q => pow_nonneg (hn q) p)
    (fun q => pow_le_pow_left₀ (hn q)
      (add_le_add_right (electronCount_le_card U q) 1) p)]
  exact ENNReal.ofReal_le_ofReal h

/-! ## Short pairs near a patch -/

open Classical in
private theorem unordered_pair_sum_le_two_mul_ordered {n : ℕ}
    (U : Set Cell) (K : Cell → Cell → ℝ)
    (hK_nn : ∀ x y, 0 ≤ K x y) (hK_sym : ∀ x y, K x y = K y x)
    (q : SectorConfig n) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        if (q i).1 ∈ U ∨ (q j).1 ∈ U then K (q i).1 (q j).1 else 0) ≤
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        U.indicator (fun _ => (1 : ℝ)) (q i).1 * K (q j).1 (q i).1 := by
  have hterm (i j : Fin n) :
      (if (q i).1 ∈ U ∨ (q j).1 ∈ U then K (q i).1 (q j).1 else 0) ≤
        U.indicator (fun _ => (1 : ℝ)) (q i).1 * K (q j).1 (q i).1 +
          U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1 := by
    have hi0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (q i).1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hj0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (q j).1 :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hk := hK_nn (q i).1 (q j).1
    rw [hK_sym (q j).1 (q i).1]
    split_ifs with h
    · rcases h with hi | hj
      · rw [indicator_of_mem hi (fun _ => (1 : ℝ)), one_mul]
        linarith [mul_nonneg hj0 hk]
      · rw [indicator_of_mem hj (fun _ => (1 : ℝ)), one_mul]
        linarith [mul_nonneg hi0 hk]
    · exact add_nonneg (mul_nonneg hi0 hk) (mul_nonneg hj0 hk)
  have h1 :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          U.indicator (fun _ => (1 : ℝ)) (q i).1 * K (q j).1 (q i).1) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          U.indicator (fun _ => (1 : ℝ)) (q i).1 * K (q j).1 (q i).1 := by
    refine Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hj).ne, Finset.mem_univ j⟩)
        (fun j _ _ => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hK_nn _ _))
  have h2 :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1) ≤
        ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j,
          U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1 := by
    calc (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
            U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1)
        = ∑ i : Fin n, ∑ j : Fin n,
            if j ∈ Finset.Iio i then
              U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp
      _ = ∑ j : Fin n, ∑ i : Fin n,
            if j ∈ Finset.Iio i then
              U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ j : Fin n, ∑ i : Fin n,
            if i ∈ Finset.univ.erase j then
              U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1 else 0 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
          split_ifs with hji her
          · exact le_rfl
          · exfalso
            exact her (Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hji).ne', Finset.mem_univ i⟩)
          · exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hK_nn _ _)
          · exact le_rfl
      _ = ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j,
            U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp
  calc (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          if (q i).1 ∈ U ∨ (q j).1 ∈ U then K (q i).1 (q j).1 else 0)
      ≤ ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
          (U.indicator (fun _ => (1 : ℝ)) (q i).1 * K (q j).1 (q i).1 +
            U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
            U.indicator (fun _ => (1 : ℝ)) (q i).1 * K (q j).1 (q i).1) +
          (∑ i : Fin n, ∑ j ∈ Finset.Iio i,
            U.indicator (fun _ => (1 : ℝ)) (q j).1 * K (q i).1 (q j).1) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          U.indicator (fun _ => (1 : ℝ)) (q i).1 * K (q j).1 (q i).1 := by
        linarith [h1, h2]

open AnnularResidual in
/-- **Short pairs near a patch.** By Hardy's inequality in the position of one partner, the
expected energy of the pairs with a member in a small ball is bounded by the weighted kinetic
energy and the second count moment on a larger ball. -/
theorem ball_pairEnergy_le (η : NeutralSmear) {r_η b : ℝ} (hη : GreenSmear r_η η.profile)
    (hb : 0 < b) (hrb : 4 * r_η ≤ b) {C₂ W : ℝ} (hC₂ : 0 ≤ C₂) (hW₀ : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Lattice), ChartFits S (8 * b) →
      ∀ {n : ℕ} (z : ColumnSpace S n), (∀ k σ, sectorMemH1 S (columnSlice z k σ)) → ∀ y₀ : Phys,
        weightedKineticEnergy S (torusBall S y₀ b) z ≤ ENNReal.ofReal W →
        (∫⁻ q, ENNReal.ofReal ((1 + electronCount (torusBall S y₀ b) q) ^ 2)
          ∂columnLaw S z) ≤ ENNReal.ofReal C₂ →
        (∫⁻ q, ENNReal.ofReal (localPairEnergy S η (torusBall S y₀ ((b / 2) / 4)) q)
          ∂columnLaw S z) ≤ ENNReal.ofReal C := by
  let a : ℝ := b / 2
  have ha : 0 < a := half_pos hb
  have hr_pos : 0 < r_η := hη.radius_pos
  obtain ⟨L_cut, hL_cut, hcut_deriv⟩ := ballCount_fderiv_bound (div_pos ha four_pos)
  let C_pair_patch : ℝ := 32 * r_η * L_cut ^ 2 * C₂ + 32 * r_η * W
  refine ⟨C_pair_patch, by dsimp [C_pair_patch]; positivity, ?_⟩
  intro S hfit n z hz y₀ hkin hcount
  change (∫⁻ q, ENNReal.ofReal (localPairEnergy S η (torusBall S y₀ ((b / 2) / 4)) q)
    ∂jetColumnLaw S z) ≤ _
  let μ_n := fermionConfigMeasure S n
  have hW : WindowFit S a :=
    windowFit_of_le_four_mul hfit (show a ≤ 4 * b by dsimp [a]; linarith)
  have hρa : 2 * r_η ≤ a := by dsimp [a]; linarith
  let b_chart := windowChartBase S y₀
  let P : Cell → Phys := chartLift S b_chart
  let χ : Phys → ℝ := ballCount y₀ (a / 4)
  let U_core : Set Cell := torusBall S y₀ (a / 4)
  let U_b : Set Cell := torusBall S y₀ b
  have hUb_meas : MeasurableSet U_b := measurableSet_radialCoreBall S y₀ b
  have h2a_eq : 2 * a = b := by dsimp [a]; ring
  -- the energy of a pair is at most the inverse square of its distance, cut off near the patch
  have hpair_dom (q : SectorConfig n) (i j : Fin n) :
      U_core.indicator (fun _ => (1 : ℝ)) (q i).1 *
          positiveShort S η ((q j).1 - (q i).1) ≤
        (2 * r_η) * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
          (χ (P (q i).1) ^ 2 * ‖P (q j).1 - P (q i).1‖⁻¹ ^ 2) := by
    by_cases hi : (q i).1 ∈ U_core
    · rw [indicator_of_mem hi (fun _ => (1 : ℝ)), one_mul]
      by_cases hne : positiveShort S η ((q j).1 - (q i).1) = 0
      · rw [hne]
        exact mul_nonneg
          (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · obtain ⟨v_i, hv_i, hqi_eq⟩ := hi
        have hvi_2a : v_i ∈ closedBall y₀ (2 * a) :=
          closedBall_subset_closedBall (by linarith) hv_i
        have hP_qi : P (q i).1 = v_i := by
          rw [← hqi_eq]
          exact hW.pos y₀ hvi_2a
        have hχ_one : χ (P (q i).1) = 1 := by
          rw [hP_qi]
          exact ballCount_plateau y₀ (div_pos ha four_pos) hv_i
        have hi_a2 : (q i).1 ∈ countWindow S y₀ (a / 2) :=
          ⟨v_i, closedBall_subset_closedBall (by linarith) hv_i, hqi_eq⟩
        have hi_a : (q i).1 ∈ countWindow S y₀ a :=
          ⟨v_i, hvi_2a, hqi_eq⟩
        have hj_a : (q j).1 ∈ countWindow S y₀ a :=
          (positiveShort_window S η hη hρa hi_a2).1 hne
        have hj_Ub : (q j).1 ∈ U_b := by
          change (q j).1 ∈ torusBall S y₀ b
          rwa [← h2a_eq]
        have hshort_le : positiveShort S η ((q j).1 - (q i).1) ≤ ‖P (q j).1 - P (q i).1‖⁻¹ :=
          hW.positiveShort_le η hη hρa ha y₀ hj_a hi_a
        obtain ⟨z', hz'_proj, hz'_lt⟩ :=
          positiveShort_ne_zero_lift S η hη hne
        have hP_proj : greenProjection S (P (q j).1 - P (q i).1) = (q j).1 - (q i).1 := by
          rw [greenProjection_sub]
          change S.lift id (P (q j).1) - S.lift id (P (q i).1) = (q j).1 - (q i).1
          rw [lift_hardyChartPosition, lift_hardyChartPosition]
        have hjP := hW.pos_mem y₀ le_rfl hj_a
        have hiP := hW.pos_mem y₀ le_rfl hi_a
        rw [mem_closedBall, dist_eq_norm] at hjP hiP
        have hP_diff_4a : ‖P (q j).1 - P (q i).1‖ ≤ 4 * a := by
          calc ‖P (q j).1 - P (q i).1‖ = ‖(P (q j).1 - y₀) - (P (q i).1 - y₀)‖ := by
                congr 1; abel
            _ ≤ ‖P (q j).1 - y₀‖ + ‖P (q i).1 - y₀‖ := norm_sub_le _ _
            _ ≤ 4 * a := by linarith
        have hz'_eq : z' = P (q j).1 - P (q i).1 :=
          lift_eq_of_small S (by positivity : 0 ≤ 4 * a) hW.fit (by linarith) hP_diff_4a
            (hz'_proj.trans hP_proj.symm)
        have hdist_le : ‖P (q j).1 - P (q i).1‖ ≤ 2 * r_η := by
          rw [← hz'_eq]
          exact hz'_lt.le
        have hinv_le_sq :
            ‖P (q j).1 - P (q i).1‖⁻¹ ≤ (2 * r_η) * (‖P (q j).1 - P (q i).1‖⁻¹ ^ 2) := by
          by_cases hd0 : ‖P (q j).1 - P (q i).1‖ = 0
          · simp [hd0]
          · have hd_pos : 0 < ‖P (q j).1 - P (q i).1‖ :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
            have h1 : (1 : ℝ) ≤ (2 * r_η) * ‖P (q j).1 - P (q i).1‖⁻¹ := by
              calc (1 : ℝ) = ‖P (q j).1 - P (q i).1‖ * ‖P (q j).1 - P (q i).1‖⁻¹ :=
                    (mul_inv_cancel₀ hd0).symm
                _ ≤ (2 * r_η) * ‖P (q j).1 - P (q i).1‖⁻¹ :=
                    mul_le_mul_of_nonneg_right hdist_le (inv_nonneg.mpr hd_pos.le)
            calc ‖P (q j).1 - P (q i).1‖⁻¹
                = 1 * ‖P (q j).1 - P (q i).1‖⁻¹ := (one_mul _).symm
              _ ≤ ((2 * r_η) * ‖P (q j).1 - P (q i).1‖⁻¹) * ‖P (q j).1 - P (q i).1‖⁻¹ :=
                  mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hd_pos.le)
              _ = (2 * r_η) * (‖P (q j).1 - P (q i).1‖⁻¹ ^ 2) := by ring
        rw [indicator_of_mem hj_Ub (fun _ => (1 : ℝ)), mul_one, hχ_one, one_pow, one_mul]
        exact hshort_le.trans hinv_le_sq
    · rw [indicator_of_notMem hi (fun _ => (1 : ℝ)), zero_mul]
      exact mul_nonneg
        (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  -- the pair energy as a sum over ordered pairs
  let pairUpper (q : SectorConfig n) : ℝ :=
    (4 * r_η) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
        (χ (P (q i).1) ^ 2 * ‖P (q j).1 - P (q i).1‖⁻¹ ^ 2)
  have hpair_pt (q : SectorConfig n) : localPairEnergy S η U_core q ≤ pairUpper q := by
    have hunord := unordered_pair_sum_le_two_mul_ordered U_core
      (fun x y => positiveShort S η (x - y))
      (fun x y => le_max_right _ _)
      (fun x y => by
        have hneg : -(y - x) = x - y := by abel
        rw [← positiveShort_neg S η (y - x), hneg])
      q
    refine hunord.trans ?_
    have hsum_le :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            U_core.indicator (fun _ => (1 : ℝ)) (q i).1 *
              positiveShort S η ((q j).1 - (q i).1)) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (2 * r_η) * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
              (χ (P (q i).1) ^ 2 * ‖P (q j).1 - P (q i).1‖⁻¹ ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair_dom q i j
    refine (mul_le_mul_of_nonneg_left hsum_le zero_le_two).trans_eq ?_
    dsimp only [pairUpper]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  have hP_meas (m : Fin n) : Measurable (fun q : SectorConfig n => P (q m).1) :=
    (measurePreserving_hardyChartPosition S b_chart).measurable.comp
      (measurable_fst.comp (measurable_pi_apply m))
  have hχ_cont : Continuous χ := (ballCount_smooth y₀ (a / 4)).continuous
  have hpairUpper_meas : Measurable pairUpper := by
    refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).const_mul _
    have hm1 : Measurable (fun q : SectorConfig n => U_b.indicator (fun _ => (1 : ℝ)) (q j).1) :=
      (measurable_const.indicator hUb_meas).comp (measurable_fst.comp (measurable_pi_apply j))
    have hm2 : Measurable (fun q : SectorConfig n => χ (P (q i).1) ^ 2) :=
      (hχ_cont.measurable.comp (hP_meas i)).pow_const 2
    have hm3 : Measurable (fun q : SectorConfig n => ‖P (q j).1 - P (q i).1‖⁻¹ ^ 2) :=
      ((hP_meas j).sub (hP_meas i)).norm.inv.pow_const 2
    exact hm1.mul (hm2.mul hm3)
  -- the cutoff and its derivatives
  have hχ_bounds_Ub (θ : Cell) :
      2 * ‖fderiv ℝ χ (P θ)‖ ^ 2 ≤ 2 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) θ ∧
        2 * χ (P θ) ^ 2 ≤ 2 * U_b.indicator (fun _ => (1 : ℝ)) θ := by
    by_cases hθ : θ ∈ U_b
    · rw [indicator_of_mem hθ (fun _ => (1 : ℝ)), mul_one, mul_one]
      have hd : ‖fderiv ℝ χ (P θ)‖ ^ 2 ≤ L_cut ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcut_deriv y₀ (P θ)) 2
      have hrg := ballCount_range y₀ (a / 4) (P θ)
      have hc : χ (P θ) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hrg.1 hrg.2 2
        simpa using this
      exact ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hθ (fun _ => (1 : ℝ)), mul_zero, mul_zero]
      have hnot_a4 : θ ∉ countWindow S y₀ (a / 4) := by
        intro ha4
        apply hθ
        exact torusBall_mono S (by simp [a]; linarith) ha4
      have hnot_supp : P θ ∉ tsupport χ := chartLift_notMem_tsupport_ballCount ha y₀ hnot_a4
      have hχ0 : χ (P θ) = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
      have hd0 : fderiv ℝ χ (P θ) = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot_supp
      simp [hχ0, hd0]
  -- Hardy's inequality in the position of one electron of the pair
  have hslice_pair (k_lvl : ℕ) (σ : Fin 2) :
      let u := columnSlice z k_lvl σ
      (∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal (pairUpper q) ∂μ_n) ≤
        ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
          (∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) *
            ENNReal.ofReal ((1 + electronCount U_b q) ^ 2) ∂μ_n) +
        ENNReal.ofReal (32 * r_η) *
          (∫⁻ q, ENNReal.ofReal
            ((1 + electronCount U_b q) *
              ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) ∂μ_n) := by
    intro u
    have hu1 : sectorMemH1 S u := hz k_lvl σ
    let term_ij (i j : Fin n) (q : SectorConfig n) : ℝ≥0∞ :=
      ENNReal.ofReal (U_b.indicator (fun _ => (1 : ℝ)) (q j).1) *
        ENNReal.ofReal (χ (P (q i).1) ^ 2 * ‖P (q j).1 - P (q i).1‖⁻¹ ^ 2) *
        ENNReal.ofReal (‖u q‖ ^ 2)
    have hterm_meas (i j : Fin n) : Measurable (term_ij i j) :=
      ((((measurable_const.indicator hUb_meas).comp
          (measurable_fst.comp (measurable_pi_apply j))).ennreal_ofReal).mul
        ((((hχ_cont.measurable.comp (hP_meas i)).pow_const 2).mul
          (((hP_meas j).sub (hP_meas i)).norm.inv.pow_const 2)).ennreal_ofReal)).mul
        (((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal)
    have hlhs_expand :
        (∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal (pairUpper q) ∂μ_n) =
          ENNReal.ofReal (4 * r_η) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫⁻ q, term_ij i j q ∂μ_n := by
      have hpt (q : SectorConfig n) :
          ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal (pairUpper q) =
            ENNReal.ofReal (4 * r_η) *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, term_ij i j q := by
        dsimp only [pairUpper]
        rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          mul_comm (ENNReal.ofReal (‖u q‖ ^ 2)) (ENNReal.ofReal (4 * r_η)), mul_assoc]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
          mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [term_ij]
        rw [ENNReal.ofReal_mul (indicator_nonneg (fun _ _ => zero_le_one) _)]
        ring
      simp_rw [hpt]
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
          Finset.measurable_sum _ fun j _ => hterm_meas i j),
        lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hterm_meas i j]
      refine congrArg (ENNReal.ofReal (4 * r_η) * ·) (Finset.sum_congr rfl fun i _ => ?_)
      exact lintegral_finsetSum _ fun j _ => hterm_meas i j
    rw [hlhs_expand]
    -- the bound for one pair
    let rhs_ij (i j : Fin n) (q : SectorConfig n) : ℝ≥0∞ :=
      4 * (ENNReal.ofReal (U_b.indicator (fun _ => (1 : ℝ)) (q j).1) *
        (ENNReal.ofReal (2 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q i).1) *
            ENNReal.ofReal (‖u q‖ ^ 2) +
          ENNReal.ofReal (2 * U_b.indicator (fun _ => (1 : ℝ)) (q i).1) *
            ENNReal.ofReal (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)))
    have hrhs_ij_meas (i j : Fin n) : Measurable (rhs_ij i j) := by
      have m_ind (m : Fin n) : Measurable fun q : SectorConfig n =>
          U_b.indicator (fun _ => (1 : ℝ)) (q m).1 :=
        (measurable_const.indicator hUb_meas).comp (measurable_fst.comp (measurable_pi_apply m))
      have m_u : Measurable fun q : SectorConfig n => ENNReal.ofReal (‖u q‖ ^ 2) :=
        ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
      have m_du : Measurable fun q : SectorConfig n =>
          ENNReal.ofReal (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) :=
        (Finset.measurable_sum _ fun d _ =>
          (Lp.stronglyMeasurable (hardySectorGradient S u i d)).measurable.norm.pow_const
            2).ennreal_ofReal
      exact (((m_ind j).ennreal_ofReal.mul
        ((((m_ind i).const_mul (2 * L_cut ^ 2)).ennreal_ofReal.mul m_u).add
          (((m_ind i).const_mul 2).ennreal_ofReal.mul m_du))).const_mul 4)
    have hfpw_ij (i : Fin n) (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        (∫⁻ q, term_ij i j q ∂μ_n) ≤ ∫⁻ q, rhs_ij i j q ∂μ_n := by
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      let Ω_j : SectorConfig n → ℝ≥0∞ :=
        fun q => ENNReal.ofReal (U_b.indicator (fun _ => (1 : ℝ)) (q j).1)
      have hΩm : Measurable Ω_j :=
        ((measurable_const.indicator hUb_meas).comp
          (measurable_fst.comp (measurable_pi_apply j))).ennreal_ofReal
      have hΩ_upd : ∀ (x : SectorConfig n) r, Ω_j (Function.update x i r) = Ω_j x :=
        fun x r => by simp only [Ω_j, Function.update_of_ne hij]
      let A_j : SectorConfig n → Phys := fun q => P (q j).1
      have hAm : Measurable A_j := hP_meas j
      have hA_upd : ∀ (x : SectorConfig n) r, A_j (Function.update x i r) = A_j x :=
        fun x r => by simp only [A_j, Function.update_of_ne hij]
      have hhardy := fibre_pole_weighted S b_chart i χ
        (ballCount_smooth y₀ (a / 4)) (cutoff_compact y₀ ha) (hW.cutoff_inside ha y₀)
        u hu1 Ω_j hΩm hΩ_upd A_j hAm hA_upd
      refine hhardy.trans ?_
      have hm_inner : Measurable fun q : SectorConfig n =>
          Ω_j q *
            (ENNReal.ofReal (2 * ‖fderiv ℝ χ (P (q i).1)‖ ^ 2) * ENNReal.ofReal (‖u q‖ ^ 2) +
              ENNReal.ofReal (2 * χ (P (q i).1) ^ 2) *
                ENNReal.ofReal (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)) := by
        have cdχ : Continuous (fderiv ℝ χ) :=
          (ballCount_smooth y₀ (a / 4)).continuous_fderiv (by simp)
        exact hΩm.mul
          (((((cdχ.norm.pow 2).const_mul 2).measurable.comp (hP_meas i)).ennreal_ofReal.mul
              (((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal)).add
            ((((hχ_cont.pow 2).const_mul 2).measurable.comp (hP_meas i)).ennreal_ofReal.mul
              ((Finset.measurable_sum _ fun d _ =>
                (Lp.stronglyMeasurable (hardySectorGradient S u i d)).measurable.norm.pow_const
                  2).ennreal_ofReal)))
      rw [← lintegral_const_mul 4 hm_inner]
      refine lintegral_mono fun q => ?_
      dsimp only [rhs_ij, Ω_j]
      obtain ⟨hbd1, hbd2⟩ := hχ_bounds_Ub (q i).1
      gcongr
    have hsum_ij_le :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫⁻ q, term_ij i j q ∂μ_n) ≤
          ∫⁻ q, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, rhs_ij i j q) ∂μ_n := by
      calc (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫⁻ q, term_ij i j q ∂μ_n)
          ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫⁻ q, rhs_ij i j q ∂μ_n :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hfpw_ij i j hj
        _ = ∫⁻ q, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, rhs_ij i j q) ∂μ_n := by
            rw [lintegral_finsetSum _ fun i _ =>
              Finset.measurable_sum _ fun j _ => hrhs_ij_meas i j]
            exact Finset.sum_congr rfl fun i _ =>
              (lintegral_finsetSum _ fun j _ => hrhs_ij_meas i j).symm
    -- the sum over the pairs is at most `(1 + N_b)² |u|² + (1 + N_b) |∇u|²`
    have hrhs_pt (q : SectorConfig n) :
        ENNReal.ofReal (4 * r_η) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, rhs_ij i j q) ≤
          ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
            (ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal ((1 + electronCount U_b q) ^ 2)) +
          ENNReal.ofReal (32 * r_η) *
            ENNReal.ofReal
              ((1 + electronCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by
      have h4_ofReal : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      have hreal_ij (i j : Fin n) :
          rhs_ij i j q = ENNReal.ofReal
            (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
              8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)) := by
        dsimp only [rhs_ij]
        have hj0 : 0 ≤ U_b.indicator (fun _ => (1 : ℝ)) (q j).1 :=
          indicator_nonneg (fun _ _ => zero_le_one) _
        have hi0 : 0 ≤ U_b.indicator (fun _ => (1 : ℝ)) (q i).1 :=
          indicator_nonneg (fun _ _ => zero_le_one) _
        have hd0 : 0 ≤ ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hp1 : 0 ≤ 2 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q i).1 :=
          mul_nonneg (by positivity) hi0
        have hp2 : 0 ≤ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q i).1 :=
          mul_nonneg zero_le_two hi0
        rw [h4_ofReal,
          ← ENNReal.ofReal_mul hp1,
          ← ENNReal.ofReal_mul hp2,
          ← ENNReal.ofReal_add (mul_nonneg hp1 (sq_nonneg _)) (mul_nonneg hp2 hd0),
          ← ENNReal.ofReal_mul hj0,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring
      simp_rw [hreal_ij]
      have hterm_nn (i j : Fin n) :
          0 ≤ 8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
              U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
            8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
              U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
              (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by
        have hj0 : 0 ≤ U_b.indicator (fun _ => (1 : ℝ)) (q j).1 :=
          indicator_nonneg (fun _ _ => zero_le_one) _
        have hi0 : 0 ≤ U_b.indicator (fun _ => (1 : ℝ)) (q i).1 :=
          indicator_nonneg (fun _ _ => zero_le_one) _
        have hd0 : 0 ≤ ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      have hsum_ofReal :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ENNReal.ofReal
              (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) =
          ENNReal.ofReal
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)]
        exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_sum_of_nonneg fun j _ => hterm_nn i j).symm
      rw [hsum_ofReal, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * r_η)]
      have herase_le (i : Fin n) :
          (∑ j ∈ Finset.univ.erase i, U_b.indicator (fun _ => (1 : ℝ)) (q j).1) ≤
            1 + electronCount U_b q := by
        have h1 : (∑ j ∈ Finset.univ.erase i, U_b.indicator (fun _ => (1 : ℝ)) (q j).1) ≤
            ∑ j : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q j).1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
        rw [← electronCount_eq_sum] at h1
        linarith
      have hreal_bound :
          (4 * r_η) *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                  8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) ≤
            (32 * r_η * L_cut ^ 2) * (‖u q‖ ^ 2 * (1 + electronCount U_b q) ^ 2) +
              (32 * r_η) *
                ((1 + electronCount U_b q) *
                  ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by
        have hi_step (i : Fin n) :
            (∑ j ∈ Finset.univ.erase i,
              (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) ≤
              8 * L_cut ^ 2 * (1 + electronCount U_b q) *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * (1 + electronCount U_b q) *
                  (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by
          have hpull_j :
              (∑ j ∈ Finset.univ.erase i,
                (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                  8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) =
              (∑ j ∈ Finset.univ.erase i, U_b.indicator (fun _ => (1 : ℝ)) (q j).1) *
                (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                  8 * (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hpull_j]
          have hi0 : 0 ≤ U_b.indicator (fun _ => (1 : ℝ)) (q i).1 :=
            indicator_nonneg (fun _ _ => zero_le_one) _
          have hd0 : 0 ≤ ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          refine (mul_le_mul_of_nonneg_right (herase_le i) (by positivity)).trans_eq ?_
          ring
        have hsum_i := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi_step i
        have hsum_rhs :
            (∑ i : Fin n,
              (8 * L_cut ^ 2 * (1 + electronCount U_b q) *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * (1 + electronCount U_b q) *
                  (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) =
            8 * L_cut ^ 2 * (1 + electronCount U_b q) * electronCount U_b q * ‖u q‖ ^ 2 +
              8 * ((1 + electronCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by
          rw [Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [electronCount_eq_sum, Finset.mul_sum, Finset.sum_mul]
          · rw [← Finset.mul_sum, mul_assoc]
        rw [hsum_rhs] at hsum_i
        have hN_nn : 0 ≤ electronCount U_b q := electronCount_nonneg U_b q
        have hsq_le : (1 + electronCount U_b q) * electronCount U_b q ≤ (1 + electronCount U_b q) ^ 2 := by
          have hid : (1 + electronCount U_b q) ^ 2 - (1 + electronCount U_b q) * electronCount U_b q =
              1 + electronCount U_b q := by ring
          linarith only [hN_nn, hid]
        have hcut_term :
            8 * L_cut ^ 2 * (1 + electronCount U_b q) * electronCount U_b q * ‖u q‖ ^ 2 ≤
              8 * L_cut ^ 2 * (1 + electronCount U_b q) ^ 2 * ‖u q‖ ^ 2 := by
          calc 8 * L_cut ^ 2 * (1 + electronCount U_b q) * electronCount U_b q * ‖u q‖ ^ 2
              = (8 * L_cut ^ 2 * ‖u q‖ ^ 2) * ((1 + electronCount U_b q) * electronCount U_b q) := by ring
            _ ≤ (8 * L_cut ^ 2 * ‖u q‖ ^ 2) * (1 + electronCount U_b q) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = 8 * L_cut ^ 2 * (1 + electronCount U_b q) ^ 2 * ‖u q‖ ^ 2 := by ring
        calc (4 * r_η) *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                  8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)))
            ≤ (4 * r_η) *
                (8 * L_cut ^ 2 * (1 + electronCount U_b q) ^ 2 * ‖u q‖ ^ 2 +
                  8 * ((1 + electronCount U_b q) *
                    ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                      ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hsum_i, hcut_term]) (by positivity)
          _ = (32 * r_η * L_cut ^ 2) * (‖u q‖ ^ 2 * (1 + electronCount U_b q) ^ 2) +
                (32 * r_η) *
                  ((1 + electronCount U_b q) *
                    ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                      ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by ring
      refine (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq ?_
      have hN_nn : 0 ≤ electronCount U_b q := electronCount_nonneg U_b q
      have hgrad_nn : 0 ≤ (1 + electronCount U_b q) *
          ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2 :=
        mul_nonneg (by linarith only [hN_nn]) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hgrad_nn)]
      exact congrArg₂ (· + ·)
        (by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * r_η * L_cut ^ 2),
              ENNReal.ofReal_mul (sq_nonneg ‖u q‖)])
        (ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * r_η))
    have hm1 : Measurable fun q : SectorConfig n =>
        ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
          (ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal ((1 + electronCount U_b q) ^ 2)) :=
      ((((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal).mul
        ((((measurable_electronCount hUb_meas).const_add 1).pow_const 2).ennreal_ofReal)).const_mul _
    calc ENNReal.ofReal (4 * r_η) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫⁻ q, term_ij i j q ∂μ_n)
        ≤ ENNReal.ofReal (4 * r_η) *
            ∫⁻ q, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, rhs_ij i j q) ∂μ_n :=
          mul_le_mul_of_nonneg_left hsum_ij_le bot_le
      _ = ∫⁻ q, ENNReal.ofReal (4 * r_η) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, rhs_ij i j q) ∂μ_n :=
          (lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
            Finset.measurable_sum _ fun j _ => hrhs_ij_meas i j)).symm
      _ ≤ ∫⁻ q,
            (ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
              (ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal ((1 + electronCount U_b q) ^ 2)) +
            ENNReal.ofReal (32 * r_η) *
              ENNReal.ofReal
                ((1 + electronCount U_b q) *
                  ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)) ∂μ_n :=
          lintegral_mono hrhs_pt
      _ = ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
            (∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) *
              ENNReal.ofReal ((1 + electronCount U_b q) ^ 2) ∂μ_n) +
          ENNReal.ofReal (32 * r_η) *
            (∫⁻ q, ENNReal.ofReal
              ((1 + electronCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) ∂μ_n) := by
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- the sum over the eigenfunctions and the spins of the tag
  calc (∫⁻ q, ENNReal.ofReal (localPairEnergy S η U_core q) ∂jetColumnLaw S z)
      ≤ ∫⁻ q, ENNReal.ofReal (pairUpper q) ∂jetColumnLaw S z :=
        lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hpair_pt q)
    _ = ∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) *
            ENNReal.ofReal (pairUpper q) ∂μ_n :=
        lintegral_jetColumnLaw_eq_tsum z hpairUpper_meas.ennreal_ofReal
    _ ≤ ∑' k_lvl : ℕ, ∑ σ : Fin 2,
          (ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
            (∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) *
              ENNReal.ofReal ((1 + electronCount U_b q) ^ 2) ∂μ_n) +
          ENNReal.ofReal (32 * r_η) *
            (∫⁻ q, ENNReal.ofReal
              ((1 + electronCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3,
                    ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2) ∂μ_n)) :=
        tsum_le_tsum fun k_lvl => Finset.sum_le_sum fun σ _ => hslice_pair k_lvl σ
    _ = ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
          (∫⁻ q, ENNReal.ofReal ((1 + electronCount U_b q) ^ 2) ∂jetColumnLaw S z) +
        ENNReal.ofReal (32 * r_η) *
          (∑' k_lvl : ℕ, ∑ σ : Fin 2,
            ∫⁻ q, ENNReal.ofReal
              ((1 + electronCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3,
                    ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2) ∂μ_n) := by
        simp only [Finset.sum_add_distrib, tsum_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [lintegral_jetColumnLaw_eq_tsum z
            ((((measurable_electronCount hUb_meas).const_add 1).pow_const 2).ennreal_ofReal),
            ← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => (Finset.mul_sum _ _ _).symm
        · rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (32 * r_η * L_cut ^ 2) * ENNReal.ofReal C₂ +
        ENNReal.ofReal (32 * r_η) * ENNReal.ofReal W :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            hcount bot_le)
          (mul_le_mul_of_nonneg_left hkin bot_le)
    _ = ENNReal.ofReal C_pair_patch := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * r_η * L_cut ^ 2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * r_η),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ## Balls of any radius -/

open AnnularResidual in
/-- **Local energies.** Uniform bounds for the weighted kinetic energy and the second count
moment on patches give the kinetic energy, the integrated squared count, the short pair energy
and the count on balls of radius `2 * D`, with a constant times `1 + D ^ 3`. -/
theorem column_local_energies (η : NeutralSmear) {a b : ℝ} (hη : GreenSmear a η.profile)
    (hab : 4 * a ≤ b) {C₂ W : ℝ} (hC₂ : 0 ≤ C₂) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Lattice), ChartFits S (8 * b) →
      ∀ {n : ℕ} (z : ColumnSpace S n), (∀ k σ, sectorMemH1 S (columnSlice z k σ)) →
        (∀ y : Phys, weightedKineticEnergy S (torusBall S y b) z ≤ ENNReal.ofReal W) →
        (∀ y : Phys, ∫⁻ q, ENNReal.ofReal ((1 + electronCount (torusBall S y (4 * b)) q) ^ 2)
          ∂columnLaw S z ≤ ENNReal.ofReal C₂) →
        ∀ (c : Phys) (D : ℝ), 0 ≤ D →
          columnKinetic S (torusBall S c (2 * D)) z +
            (∫⁻ q, ENNReal.ofReal (localCountSq S c (closedBall 0 (2 * D + a)) (5 * a) q +
              localPairEnergy S η (torusBall S c (2 * D)) q) ∂columnLaw S z) +
            (∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c (2 * D + a)) q)
              ∂columnLaw S z) ≤ ENNReal.ofReal (C * (1 + D ^ 3)) := by
  have ha : 0 < a := hη.radius_pos
  have hb : 0 < b := by linarith
  have hbh : 0 < b / 2 := half_pos hb
  have hb16 : 0 < (b / 2) / 8 := by positivity
  obtain ⟨P, hP, pair⟩ := ball_pairEnergy_le η hη hb hab hC₂ hW
  let V : ℝ := volume.real (closedBall (0 : Phys) b)
  have hV : 0 ≤ V := measureReal_nonneg
  let g₀ := polyGridConst (b / 2) 0
  let g₁ := polyGridConst (b / 2) a
  let g₂ := polyGridConst ((b / 2) / 8) 0
  have hg₀ : 0 ≤ g₀ := polyGridConst_nonneg hbh 0
  have hg₁ : 0 ≤ g₁ := polyGridConst_nonneg hbh a
  have hg₂ : 0 ≤ g₂ := polyGridConst_nonneg hb16 0
  refine ⟨g₀ * W + (V * (g₁ * C₂) + g₂ * P) + g₁ * C₂, by positivity, ?_⟩
  intro S hfit n z hz kin count c D hD
  let μ := columnLaw S z
  have hD3 : 0 ≤ 1 + D ^ 3 := by positivity
  -- The grid for the counts.
  let m := ⌈(2 * D + a) / (b / 2)⌉₊
  let ι := Fin 3 → Fin (2 * m + 1)
  let g (j : ι) : Phys := integerGrid (b / 2) m j
  let N (j : ι) (q : SectorConfig n) := (1 + electronCount (torusBall S (c + g j) (4 * b)) q) ^ 2
  have card₁ : (Fintype.card ι : ℝ) ≤ g₁ * (1 + D ^ 3) := grid_card_le_of_nonneg hbh ha.le hD
  have cover : closedBall (0 : Phys) (2 * D + a) ⊆ ⋃ j : ι, closedBall (g j) b := by
    simpa only [zero_add, show 2 * (b / 2) = b by ring] using
      closedBall_subset_grid (0 : Phys) (2 * D + a) hbh
  have cover' : torusBall S c (2 * D + a) ⊆ ⋃ j : ι, torusBall S (c + g j) b := by
    simpa only [show 2 * (b / 2) = b by ring] using torusBall_subset_grid S c (2 * D + a) hbh
  have N0 (j : ι) (q : SectorConfig n) : 0 ≤ N j q := sq_nonneg _
  have Nm (j : ι) : Measurable (N j) :=
    ((measurable_electronCount (measurableSet_radialCoreBall S _ _)).const_add 1).pow_const 2
  have le_N (j : ι) (q : SectorConfig n) {U : Set Cell}
      (hU : U ⊆ torusBall S (c + g j) (4 * b)) :
      electronCount U q ^ 2 ≤ N j q ∧ electronCount U q ≤ N j q := by
    have h₀ := electronCount_nonneg U q
    have h₁ := electronCount_mono hU q
    exact ⟨pow_le_pow_left₀ h₀ (by linarith) 2, by dsimp only [N]; nlinarith⟩
  have sumN {v : ℝ} (hv : 0 ≤ v) : ∫⁻ q, ENNReal.ofReal (v * ∑ j, N j q) ∂μ ≤
      ENNReal.ofReal (v * (g₁ * C₂) * (1 + D ^ 3)) := by
    refine (lintegral_ofReal_mul_sum_le μ hv N Nm N0 fun j => count (c + g j)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ v * (g₁ * (1 + D ^ 3) * C₂) := by gcongr
      _ = _ := by ring
  -- The integrated squared count.
  have squares (q : SectorConfig n) :
      localCountSq S c (closedBall 0 (2 * D + a)) (5 * a) q ≤ V * ∑ j, N j q := by
    let F (v : Phys) := ∑ j : ι, (closedBall (g j) b).indicator (fun _ => N j q) v
    have each (j : ι) : Integrable ((closedBall (g j) b).indicator fun _ => N j q) volume :=
      (integrableOn_const (isCompact_closedBall (g j) b).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have F0 (v : Phys) : 0 ≤ F v :=
      Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => N0 j q) v
    have Fi : Integrable F volume := integrable_finsetSum _ fun j _ => each j
    have dom : ∀ v ∈ closedBall (0 : Phys) (2 * D + a),
        electronCount (torusBall S (c + v) (5 * a)) q ^ 2 ≤ F v := by
      intro v hv
      obtain ⟨j, hj⟩ := mem_iUnion.mp (cover hv)
      have sub : torusBall S (c + v) (5 * a) ⊆ torusBall S (c + g j) (4 * b) :=
        torusBall_mono S (by rw [dist_add_left]; linarith [mem_closedBall.mp hj])
      refine (le_N j q sub).1.trans ?_
      rw [← indicator_of_mem hj (fun _ => N j q)]
      exact Finset.single_le_sum
        (f := fun k => (closedBall (g k) b).indicator (fun _ => N k q) v)
        (fun k _ => indicator_nonneg (fun _ _ => N0 k q) v) (Finset.mem_univ j)
    calc localCountSq S c (closedBall 0 (2 * D + a)) (5 * a) q
        ≤ ∫ v in closedBall 0 (2 * D + a), F v :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) Fi.integrableOn
            ((ae_restrict_iff' measurableSet_closedBall).mpr (ae_of_all _ dom))
      _ ≤ ∫ v, F v := setIntegral_le_integral Fi (ae_of_all _ F0)
      _ = V * ∑ j, N j q := by
          rw [integral_finsetSum _ fun j _ => each j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
            show volume.real (closedBall (g j) b) = V by
              simp only [V, Measure.real, Measure.addHaar_closedBall_center]]
  -- The short pairs.
  let m' := ⌈(2 * D + 0) / ((b / 2) / 8)⌉₊
  let κ := Fin 3 → Fin (2 * m' + 1)
  let U (j : κ) : Set Cell := torusBall S (c + integerGrid ((b / 2) / 8) m' j) ((b / 2) / 4)
  have cover₂ : torusBall S c (2 * D) ⊆ ⋃ j : κ, U j := by
    simpa only [add_zero, show 2 * ((b / 2) / 8) = (b / 2) / 4 by ring] using
      torusBall_subset_grid S c (2 * D + 0) hb16
  have card₂ : (Fintype.card κ : ℝ) ≤ g₂ * (1 + D ^ 3) := grid_card_le_of_nonneg hb16 le_rfl hD
  have near (y : Phys) : ∫⁻ q, ENNReal.ofReal ((1 + electronCount (torusBall S y b) q) ^ 2) ∂μ ≤
      ENNReal.ofReal C₂ := by
    refine (lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_).trans (count y)
    have h₀ := electronCount_nonneg (torusBall S y b) q
    refine pow_le_pow_left₀ (by linarith) (add_le_add le_rfl (electronCount_mono ?_ q)) 2
    exact torusBall_mono S (by rw [dist_self]; linarith)
  have pairs : ∫⁻ q, ENNReal.ofReal (1 * ∑ j, localPairEnergy S η (U j) q) ∂μ ≤
      ENNReal.ofReal (g₂ * P * (1 + D ^ 3)) := by
    refine (lintegral_ofReal_mul_sum_le μ zero_le_one (fun j q => localPairEnergy S η (U j) q)
      (fun j => measurable_localPairEnergy S η hη (measurableSet_radialCoreBall S _ _))
      (fun j q => localPairEnergy_nonneg S η (U j) q)
      (fun j => pair S hfit z hz _ (kin _) (near _))).trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ 1 * (g₂ * (1 + D ^ 3) * P) := by gcongr
      _ = _ := by ring
  have middle : ∫⁻ q, ENNReal.ofReal (localCountSq S c (closedBall 0 (2 * D + a)) (5 * a) q +
      localPairEnergy S η (torusBall S c (2 * D)) q) ∂μ ≤
        ENNReal.ofReal ((V * (g₁ * C₂) + g₂ * P) * (1 + D ^ 3)) := by
    calc _ ≤ ∫⁻ q, (ENNReal.ofReal (V * ∑ j, N j q) +
          ENNReal.ofReal (1 * ∑ j, localPairEnergy S η (U j) q)) ∂μ := by
          refine lintegral_mono fun q => ?_
          rw [← ENNReal.ofReal_add (mul_nonneg hV (Finset.sum_nonneg fun j _ => N0 j q))
            (mul_nonneg zero_le_one (Finset.sum_nonneg fun j _ => localPairEnergy_nonneg S η (U j) q)),
            one_mul]
          exact ENNReal.ofReal_le_ofReal
            (add_le_add (squares q) (localPairEnergy_le_sum S η U cover₂ q))
      _ ≤ ENNReal.ofReal (V * (g₁ * C₂) * (1 + D ^ 3)) +
          ENNReal.ofReal (g₂ * P * (1 + D ^ 3)) := by
          rw [lintegral_add_left
            ((Finset.measurable_sum _ fun j _ => Nm j).const_mul V).ennreal_ofReal]
          exact add_le_add (sumN hV) pairs
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  -- The count and the kinetic energy.
  have number : ∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c (2 * D + a)) q) ∂μ ≤
      ENNReal.ofReal (g₁ * C₂ * (1 + D ^ 3)) := by
    refine (lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_).trans
      ((sumN zero_le_one).trans_eq (by rw [one_mul]))
    rw [one_mul]
    exact ((electronCount_mono cover' q).trans
      (LocalEnergy.electronCount_iUnion_le _ q)).trans (Finset.sum_le_sum fun j _ =>
        (le_N j q (torusBall_mono S (by rw [dist_self]; linarith))).2)
  have kinetic : columnKinetic S (torusBall S c (2 * D)) z ≤
      ENNReal.ofReal (g₀ * W * (1 + D ^ 3)) := by
    refine (columnKinetic_le_grid hb hW z kin c (2 * D)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := grid_card_le_of_nonneg hbh le_rfl hD
    rw [add_zero] at h
    calc _ ≤ g₀ * (1 + D ^ 3) * W := mul_le_mul_of_nonneg_right h hW
      _ = _ := by ring
  refine (add_le_add (add_le_add kinetic middle) number).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end ThermalCrystals.Ground.FieldWeightedJets
