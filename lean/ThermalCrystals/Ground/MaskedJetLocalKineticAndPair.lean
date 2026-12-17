import ThermalCrystals.Ground.MaskedJetPatchWeightedKinetic

/-!
# Layer A: Fixed-patch pair Hardy and arbitrary-`0 ≤ D` unnormalized column budgets

Completes Layer A (polynomial ball cover, arbitrary `Z ≥ 0` nuclear or interstitial
physical centre `c : Phys`):

1. **Polynomial cubic grid cardinality for all `0 ≤ D`:** `grid_card_le_of_nonneg` bounds the
   `(2 ⌈(2D + r₀)/h⌉ + 1)³` cubic cover of `closedBall c (2D + r₀)` and
   `radialCoreBall S c (2D + r₀)` by `C_grid(h, r₀) * (1 + D ^ 3)` for every `0 ≤ D` via
   `one_add_cube_le_four_mul_one_add_cube`, with `C_grid(h, r₀)` chosen from `(h, r₀)` alone.
2. **Fixed-patch short-pair Hardy bound (`patch_pairBudget_le`):** bounds the expectation of
   `pairBudget S η (radialCoreBall S y₀ ((b / 2) / 4))` against `jetColumnLaw S z` uniformly in
   `(l, hl, E, c, y₀, z)` via `SharedTaggedHessianShortTagCost.frozen_pole_weighted`, combining
   the `(1 + N_b)`-weighted localized slice gradient bound `column_patch_weighted_kinetic_le` with
   the `p = 2` spectator count moment `JetPatchMomentInputs.patch_count_moment_le 2 y₀`.
3. **Full Layer A assembly (`masked_column_budgets_of_patch_inputs`):** proves
   `masked_column_budgets_of_patch_inputs_statement` in full for every `0 ≤ D` and every physical
   centre `c : Phys` (`Z ≥ 0`, nuclear or interstitial), choosing `C_bud ≥ 0` before
   `(D, l, hl, E, c, z)`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport LocalBudget RadialCountGate BlobBudget
open PhysicalSpectator TaggedHessian ShellExcision

/-! ## 1. Polynomial cubic grid cardinality for arbitrary `0 ≤ D` -/

/-- Explicit polynomial cover constant `4 * (max (4 / h) (2 * r₀ / h + 3)) ^ 3` depending only on
the grid spacing `h > 0` and fixed radius offset `r₀ ≥ 0`. -/
def polyGridConst (h r₀ : ℝ) : ℝ :=
  4 * (max (4 / h) (2 * r₀ / h + 3)) ^ 3

theorem polyGridConst_nonneg {h : ℝ} (hh : 0 < h) (r₀ : ℝ) :
    0 ≤ polyGridConst h r₀ := by
  have hM : 0 ≤ max (4 / h) (2 * r₀ / h + 3) :=
    le_trans (by positivity) (le_max_left _ _)
  unfold polyGridConst
  positivity

/-- For every grid spacing `0 < h`, fixed offset `0 ≤ r₀`, and scale `0 ≤ D`, the cubic cover index
set `Fin 3 → Fin (2 * ⌈(2 * D + r₀) / h⌉₊ + 1)` has cardinality at most
`polyGridConst h r₀ * (1 + D ^ 3)`. -/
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

/-! ## 2. Bounded-observable and moment expectations under `jetColumnLaw` -/

/-- Exact evaluation of `∫⁻ q, ENNReal.ofReal (f q) ∂jetColumnLaw S z` for any bounded nonnegative
measurable spectator observable `f`. -/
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

/-- Constant expectation bound `∫⁻ _q, ENNReal.ofReal K ∂jetColumnLaw S z ≤ ENNReal.ofReal (K * C_mass ^ 2)`
for any column `‖z‖ ≤ C_mass`. -/
theorem lintegral_const_jetColumnLaw_le {S : Lattice} {n : ℕ}
    (z : ColumnSpace S n) {C_mass K : ℝ} (hK : 0 ≤ K)
    (hz : ‖z‖ ≤ C_mass) :
    (∫⁻ _q, ENNReal.ofReal K ∂jetColumnLaw S z) ≤ ENNReal.ofReal (K * C_mass ^ 2) := by
  rw [lintegral_jetColumnLaw_eq_ofReal_columnIntegral z measurable_const
    (fun _ => hK) (fun _ => le_rfl), integral_const_mul]
  have hnorm_z : ‖z‖ ^ 2 = ∫ w, ‖z w‖ ^ 2 ∂columnMeasure S n := by
    have h := norm_sq_toLp (Lp.memLp z)
    rwa [Lp.toLp_coeFn] at h
  rw [← hnorm_z]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hK)

/-- Fixed-patch `p`-th spectator count moment bound on `jetColumnLaw` from `JetPatchMomentInputs`. -/
theorem lintegral_patch_count_moment_jetColumnLaw_le {Λ : Lattice} {M : NeutralMotif Λ}
    {η : NeutralSmear} {r_η : ℝ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {b C_mass C_res C_fld : ℝ} {C_cnt : ℕ → ℝ}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hinp : JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt z)
    (p : ℕ) (y₀ : Phys) :
    (∫⁻ q, ENNReal.ofReal
        (((1 + taggedCount (radialCoreBall (Λ.supercell l hl) y₀ b) q : ℝ) ^ p))
      ∂jetColumnLaw (Λ.supercell l hl) z) ≤
      ENNReal.ofReal (C_cnt p) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  have hnn (q : SectorConfig n) : 0 ≤ 1 + taggedCount (radialCoreBall S y₀ b) q := by
    linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S y₀ b) q]
  have hbdd (q : SectorConfig n) :
      (1 + taggedCount (radialCoreBall S y₀ b) q) ^ p ≤ (1 + (n : ℝ)) ^ p :=
    pow_le_pow_left₀ (hnn q)
      (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S y₀ b) q]) p
  rw [lintegral_jetColumnLaw_eq_ofReal_columnIntegral z
    (((measurable_taggedCount (measurableSet_radialCoreBall S y₀ b)).const_add 1).pow_const p)
    (fun q => pow_nonneg (hnn q) p)
    hbdd]
  exact ENNReal.ofReal_le_ofReal (hinp.patch_count_moment_le p y₀)

/-- Fixed-patch restored neutral field energy bound on `jetColumnLaw` (via spin independence of
`chargeList M hl (tagJoin ...)`). -/
theorem lintegral_patch_restoredField_jetColumnLaw_le {Λ : Lattice} {M : NeutralMotif Λ}
    {η : NeutralSmear} {r_η : ℝ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {b C_mass C_res C_fld : ℝ} {C_cnt : ℕ → ℝ}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hinp : JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt z) (v₀ : Phys) :
    (∫⁻ q, ENNReal.ofReal
        (WardShell.fieldEnergy (closedBall v₀ b)
          (smearChart (Λ.supercell l hl) E.cell.green η
            (chargeList M hl (tagJoin (particles_succ M hl)
              ((cellPoint (Λ.supercell l hl) c, 0), q)))
            (toCoord (Λ.supercell l hl) c)))
      ∂jetColumnLaw (Λ.supercell l hl) z) ≤
      ENNReal.ofReal C_fld := by
  let S := Λ.supercell l hl
  let hN := particles_succ M hl
  let z₀ := cellPoint S c
  let F_x := fun x : SectorConfig (M.q * l ^ 3) =>
    WardShell.fieldEnergy (closedBall v₀ b)
      (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c))
  have hFx_meas : Measurable F_x :=
    fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c v₀ b
  have hFq_meas : Measurable (fun q : SectorConfig (spectators M l) =>
      F_x (tagJoin hN ((z₀, 0), q))) :=
    hFx_meas.comp ((tagJoin hN).measurable.comp (measurable_const.prodMk measurable_id))
  have hspin_eq (σ : Fin 2) (q : SectorConfig (spectators M l)) :
      F_x (tagJoin hN ((z₀, 0), q)) = F_x (tagJoin hN ((z₀, σ), q)) := by
    dsimp only [F_x]
    have hcl : chargeList M hl (tagJoin hN ((z₀, 0), q)) =
        chargeList M hl (tagJoin hN ((z₀, σ), q)) := by
      unfold chargeList
      congr 1
      rw [List.ofFn_inj]
      funext p
      simp only [tagJoin_apply]
      cases Fin.cast hN p using Fin.cases with
      | zero => rfl
      | succ m => rfl
    rw [hcl]
  have heq :
      (∫⁻ q, ENNReal.ofReal (F_x (tagJoin hN ((z₀, 0), q))) ∂jetColumnLaw S z) =
        ∫⁻ x, ENNReal.ofReal (F_x x) ∂jetTagConfigLaw S hN z₀ z := by
    rw [lintegral_jetColumnLaw_eq_tsum z hFq_meas.ennreal_ofReal,
      lintegral_jetTagConfigLaw_eq_tsum hN z₀ z hFx_meas.ennreal_ofReal]
    refine tsum_congr fun k => Finset.sum_congr rfl fun σ _ => lintegral_congr fun q => ?_
    rw [hspin_eq σ q]
  rw [heq]
  exact hinp.patch_restoredField_le v₀

/-! ## 3. Fixed-patch short-pair Hardy bound (`patch_pairBudget_le`) -/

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

/-- **Fixed-patch short-pair Hardy bound (partner-count local Hardy).**
From `JetPatchMomentInputs` on any masked column `z` with hole radius `b > 0` (`4 * r_η ≤ b`,
`ChartFits S (8 * b)`), the expected short-pair budget on `radialCoreBall S y₀ ((b / 2) / 4)` is
bounded by `ENNReal.ofReal C_pair_patch`, uniformly in `(l, hl, E, c, y₀, z)`. -/
theorem patch_pairBudget_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ r_η b : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (hb : 0 < b) (hrb : 4 * r_η ≤ b)
    (C_mass C_res C_fld : ℝ) (C_cnt : ℕ → ℝ)
    (hC_mass : 0 ≤ C_mass) (hC_res : 0 ≤ C_res) (hC_fld : 0 ≤ C_fld)
    (hC_cnt : ∀ p, 0 ≤ C_cnt p) :
    ∃ C_pair_patch : ℝ, 0 ≤ C_pair_patch ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c y₀ : Phys)
        (z : ColumnSpace (Λ.supercell l hl) (spectators M l)),
        ChartFits (Λ.supercell l hl) (8 * b) →
        JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt z →
        (∫⁻ q, ENNReal.ofReal
            (pairBudget (Λ.supercell l hl) η
              (radialCoreBall (Λ.supercell l hl) y₀ ((b / 2) / 4)) q)
          ∂jetColumnLaw (Λ.supercell l hl) z) ≤
          ENNReal.ofReal C_pair_patch := by
  let a : ℝ := b / 2
  have ha : 0 < a := half_pos hb
  have hr_pos : 0 < r_η := hη.radius_pos
  obtain ⟨C_wkin, hC_wkin, hwkin⟩ :=
    column_patch_weighted_kinetic_le M η hη hδ hsep hrδ hb hrb C_mass C_res C_fld C_cnt
      hC_mass hC_res hC_fld hC_cnt
  obtain ⟨L_cut, hL_cut, hcut_deriv⟩ := ballCount_fderiv_bound (div_pos ha four_pos)
  let C_pair_patch : ℝ := 32 * r_η * L_cut ^ 2 * C_cnt 2 + 32 * r_η * C_wkin
  have hC_pair_nn : 0 ≤ C_pair_patch := by
    have := hC_cnt 2
    dsimp [C_pair_patch]
    positivity
  refine ⟨C_pair_patch, hC_pair_nn, ?_⟩
  intro l hl E c y₀ z hfit hinp
  let S := Λ.supercell l hl
  let n := spectators M l
  let μ_n := fermionConfigMeasure S n
  have hW : WindowFit S a :=
    windowFit_of_le_four_mul hfit (show a ≤ 4 * b by dsimp [a]; linarith)
  have hρa : 2 * r_η ≤ a := by dsimp [a]; linarith
  let b_chart := windowChartBase S y₀
  let P : Cell → Phys := hardyChartPosition S b_chart
  let χ : Phys → ℝ := ballCount y₀ (a / 4)
  let U_core : Set Cell := radialCoreBall S y₀ (a / 4)
  let U_b : Set Cell := radialCoreBall S y₀ b
  have hUb_meas : MeasurableSet U_b := measurableSet_radialCoreBall S y₀ b
  have h2a_eq : 2 * a = b := by dsimp [a]; ring
  -- Pointwise domination of each ordered pair `(i, j)` (`j ≠ i`) by `χ(P(q_i))² |P(q_j) - P(q_i)|⁻²`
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
          (positiveShort_window S η hη newtonEnclosedMassLaw hρa hi_a2).1 hne
        have hj_Ub : (q j).1 ∈ U_b := by
          change (q j).1 ∈ radialCoreBall S y₀ b
          rwa [← h2a_eq]
        have hshort_le : positiveShort S η ((q j).1 - (q i).1) ≤ ‖P (q j).1 - P (q i).1‖⁻¹ :=
          hW.positiveShort_le η hη newtonEnclosedMassLaw hρa ha y₀ hj_a hi_a
        obtain ⟨z', hz'_proj, hz'_lt⟩ :=
          positiveShort_ne_zero_lift S η hη newtonEnclosedMassLaw hne
        have hP_proj : greenProjection S (P (q j).1 - P (q i).1) = (q j).1 - (q i).1 := by
          rw [greenProjection_sub_reloc]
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
  -- Pointwise bound on `pairBudget S η U_core q`
  let pairUpper (q : SectorConfig n) : ℝ :=
    (4 * r_η) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
        (χ (P (q i).1) ^ 2 * ‖P (q j).1 - P (q i).1‖⁻¹ ^ 2)
  have hpair_pt (q : SectorConfig n) : pairBudget S η U_core q ≤ pairUpper q := by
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
  -- Cutoff and cutoff-derivative bounds on/off `U_b`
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
        exact radialCoreBall_mono S (by simp [a]; linarith) ha4
      have hnot_supp : P θ ∉ tsupport χ := hW.cutoff_off ha y₀ hnot_a4
      have hχ0 : χ (P θ) = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
      have hd0 : fderiv ℝ χ (P θ) = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot_supp
      simp [hχ0, hd0]
  -- Apply `frozen_pole_weighted` slice by slice!
  have hslice_pair (k_lvl : ℕ) (σ : Fin 2) :
      let u := columnSlice z k_lvl σ
      (∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal (pairUpper q) ∂μ_n) ≤
        ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
          (∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) *
            ENNReal.ofReal ((1 + taggedCount U_b q) ^ 2) ∂μ_n) +
        ENNReal.ofReal (32 * r_η) *
          (∫⁻ q, ENNReal.ofReal
            ((1 + taggedCount U_b q) *
              ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) ∂μ_n) := by
    intro u
    have hu1 : sectorMemH1 S u := hinp.opDomain.memH1 k_lvl σ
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
    -- Bound each `(i, j)` (`j ∈ Finset.univ.erase i`) by `frozen_pole_weighted`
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
      have hhardy := frozen_pole_weighted S b_chart i χ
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
    -- Pointwise collapse of `∑ i, ∑ j ≠ i, rhs_ij i j q` into `(1 + N_b)² |u|²` + `(1 + N_b) |∇u|²`
    have hrhs_pt (q : SectorConfig n) :
        ENNReal.ofReal (4 * r_η) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, rhs_ij i j q) ≤
          ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
            (ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal ((1 + taggedCount U_b q) ^ 2)) +
          ENNReal.ofReal (32 * r_η) *
            ENNReal.ofReal
              ((1 + taggedCount U_b q) *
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
            1 + taggedCount U_b q := by
        have h1 : (∑ j ∈ Finset.univ.erase i, U_b.indicator (fun _ => (1 : ℝ)) (q j).1) ≤
            ∑ j : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q j).1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
        rw [← LocalBudget.taggedCount_eq_sum] at h1
        linarith
      have hreal_bound :
          (4 * r_η) *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                  8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) ≤
            (32 * r_η * L_cut ^ 2) * (‖u q‖ ^ 2 * (1 + taggedCount U_b q) ^ 2) +
              (32 * r_η) *
                ((1 + taggedCount U_b q) *
                  ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by
        have hi_step (i : Fin n) :
            (∑ j ∈ Finset.univ.erase i,
              (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) ≤
              8 * L_cut ^ 2 * (1 + taggedCount U_b q) *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * (1 + taggedCount U_b q) *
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
              (8 * L_cut ^ 2 * (1 + taggedCount U_b q) *
                  U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                8 * (1 + taggedCount U_b q) *
                  (U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2))) =
            8 * L_cut ^ 2 * (1 + taggedCount U_b q) * taggedCount U_b q * ‖u q‖ ^ 2 +
              8 * ((1 + taggedCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by
          rw [Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [LocalBudget.taggedCount_eq_sum, Finset.mul_sum, Finset.sum_mul]
          · rw [← Finset.mul_sum, mul_assoc]
        rw [hsum_rhs] at hsum_i
        have hN_nn : 0 ≤ taggedCount U_b q := LocalBudget.taggedCount_nonneg U_b q
        have hsq_le : (1 + taggedCount U_b q) * taggedCount U_b q ≤ (1 + taggedCount U_b q) ^ 2 := by
          have hid : (1 + taggedCount U_b q) ^ 2 - (1 + taggedCount U_b q) * taggedCount U_b q =
              1 + taggedCount U_b q := by ring
          linarith only [hN_nn, hid]
        have hcut_term :
            8 * L_cut ^ 2 * (1 + taggedCount U_b q) * taggedCount U_b q * ‖u q‖ ^ 2 ≤
              8 * L_cut ^ 2 * (1 + taggedCount U_b q) ^ 2 * ‖u q‖ ^ 2 := by
          calc 8 * L_cut ^ 2 * (1 + taggedCount U_b q) * taggedCount U_b q * ‖u q‖ ^ 2
              = (8 * L_cut ^ 2 * ‖u q‖ ^ 2) * ((1 + taggedCount U_b q) * taggedCount U_b q) := by ring
            _ ≤ (8 * L_cut ^ 2 * ‖u q‖ ^ 2) * (1 + taggedCount U_b q) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = 8 * L_cut ^ 2 * (1 + taggedCount U_b q) ^ 2 * ‖u q‖ ^ 2 := by ring
        calc (4 * r_η) *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (8 * L_cut ^ 2 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 * ‖u q‖ ^ 2 +
                  8 * U_b.indicator (fun _ => (1 : ℝ)) (q j).1 *
                    U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    (∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)))
            ≤ (4 * r_η) *
                (8 * L_cut ^ 2 * (1 + taggedCount U_b q) ^ 2 * ‖u q‖ ^ 2 +
                  8 * ((1 + taggedCount U_b q) *
                    ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                      ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hsum_i, hcut_term]) (by positivity)
          _ = (32 * r_η * L_cut ^ 2) * (‖u q‖ ^ 2 * (1 + taggedCount U_b q) ^ 2) +
                (32 * r_η) *
                  ((1 + taggedCount U_b q) *
                    ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                      ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) := by ring
      refine (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq ?_
      have hN_nn : 0 ≤ taggedCount U_b q := LocalBudget.taggedCount_nonneg U_b q
      have hgrad_nn : 0 ≤ (1 + taggedCount U_b q) *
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
          (ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal ((1 + taggedCount U_b q) ^ 2)) :=
      ((((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal).mul
        ((((measurable_taggedCount hUb_meas).const_add 1).pow_const 2).ennreal_ofReal)).const_mul _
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
              (ENNReal.ofReal (‖u q‖ ^ 2) * ENNReal.ofReal ((1 + taggedCount U_b q) ^ 2)) +
            ENNReal.ofReal (32 * r_η) *
              ENNReal.ofReal
                ((1 + taggedCount U_b q) *
                  ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2)) ∂μ_n :=
          lintegral_mono hrhs_pt
      _ = ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
            (∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) *
              ENNReal.ofReal ((1 + taggedCount U_b q) ^ 2) ∂μ_n) +
          ENNReal.ofReal (32 * r_η) *
            (∫⁻ q, ENNReal.ofReal
              ((1 + taggedCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3, ‖hardySectorGradient S u i d q‖ ^ 2) ∂μ_n) := by
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Sum over all slices `(k_lvl : ℕ)` and `(σ : Fin 2)`
  calc (∫⁻ q, ENNReal.ofReal (pairBudget S η U_core q) ∂jetColumnLaw S z)
      ≤ ∫⁻ q, ENNReal.ofReal (pairUpper q) ∂jetColumnLaw S z :=
        lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hpair_pt q)
    _ = ∑' k_lvl : ℕ, ∑ σ : Fin 2,
          ∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) *
            ENNReal.ofReal (pairUpper q) ∂μ_n :=
        lintegral_jetColumnLaw_eq_tsum z hpairUpper_meas.ennreal_ofReal
    _ ≤ ∑' k_lvl : ℕ, ∑ σ : Fin 2,
          (ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
            (∫⁻ q, ENNReal.ofReal (‖columnSlice z k_lvl σ q‖ ^ 2) *
              ENNReal.ofReal ((1 + taggedCount U_b q) ^ 2) ∂μ_n) +
          ENNReal.ofReal (32 * r_η) *
            (∫⁻ q, ENNReal.ofReal
              ((1 + taggedCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3,
                    ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2) ∂μ_n)) :=
        tsum_le_tsum fun k_lvl => Finset.sum_le_sum fun σ _ => hslice_pair k_lvl σ
    _ = ENNReal.ofReal (32 * r_η * L_cut ^ 2) *
          (∫⁻ q, ENNReal.ofReal ((1 + taggedCount U_b q) ^ 2) ∂jetColumnLaw S z) +
        ENNReal.ofReal (32 * r_η) *
          (∑' k_lvl : ℕ, ∑ σ : Fin 2,
            ∫⁻ q, ENNReal.ofReal
              ((1 + taggedCount U_b q) *
                ∑ i : Fin n, U_b.indicator (fun _ => (1 : ℝ)) (q i).1 *
                  ∑ d : Fin 3,
                    ‖hardySectorGradient S (columnSlice z k_lvl σ) i d q‖ ^ 2) ∂μ_n) := by
        simp only [Finset.sum_add_distrib, tsum_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [lintegral_jetColumnLaw_eq_tsum z
            ((((measurable_taggedCount hUb_meas).const_add 1).pow_const 2).ennreal_ofReal),
            ← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => (Finset.mul_sum _ _ _).symm
        · rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (32 * r_η * L_cut ^ 2) * ENNReal.ofReal (C_cnt 2) +
        ENNReal.ofReal (32 * r_η) * ENNReal.ofReal C_wkin :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (lintegral_patch_count_moment_jetColumnLaw_le hinp 2 y₀) bot_le)
          (mul_le_mul_of_nonneg_left (hwkin l hl E c y₀ z hfit hinp).2 bot_le)
    _ = ENNReal.ofReal C_pair_patch := by
        have hc2 := hC_cnt 2
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * r_η * L_cut ^ 2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * r_η),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ## 4. Main Layer A Theorem: `masked_column_budgets_of_patch_inputs` -/

private theorem taggedCount_tagJoin_le {N n : ℕ} (hN : N = n + 1)
    (U : Set Cell) (z₀ : Cell) (σ : Fin 2) (q : SectorConfig n) :
    taggedCount U (tagJoin hN ((z₀, σ), q)) ≤ 1 + taggedCount U q := by
  subst hN
  rw [LocalBudget.taggedCount_eq_sum, Fin.sum_univ_succ, LocalBudget.taggedCount_eq_sum]
  have h0 : U.indicator (fun _ => (1 : ℝ)) (tagJoin rfl ((z₀, σ), q) 0).1 ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) _
  have hsucc : ∀ m : Fin n, (tagJoin rfl ((z₀, σ), q) m.succ).1 = (q m).1 := fun m => by
    rw [tagJoin_apply]
    rfl
  simp_rw [hsucc]
  linarith only [h0]

/-- **Layer A, main statement (polynomial ball cover, arbitrary `Z ≥ 0` physical centre `c`):**
from fixed-patch count, restored-field, and global `L²` hole-spectator residual bounds
`JetPatchMomentInputs` on any masked column `z` with hole radius `b > 0` (`4 * r_η ≤ b`), all four
unnormalized local budgets `JetUnnormalizedBudgets` hold for every `0 ≤ D` with `C_bud ≥ 0` chosen
from `(Λ, M, η, δ, r_η, b, C_mass, C_res, C_fld, C_cnt)` before `(D, l, hl, E, c, z)`. -/
theorem masked_column_budgets_of_patch_inputs :
    masked_column_budgets_of_patch_inputs_statement := by
  intro Λ M η δ r_η b hη hδ hsep hrδ hb hrb C_mass C_res C_fld C_cnt hC_mass hC_res hC_fld hC_cnt
  let _ := M.fintypeSite
  have hr_nn : 0 ≤ r_η := hη.radius_pos.le
  have hbh : 0 < b / 2 := half_pos hb
  have hb16 : 0 < (b / 2) / 8 := by positivity
  -- Uniform fixed-patch constants chosen BEFORE `(D, l, hl, E, c, z)`!
  obtain ⟨C_wkin, hC_wkin, hwkin⟩ :=
    column_patch_weighted_kinetic_le M η hη hδ hsep hrδ hb hrb C_mass C_res C_fld C_cnt
      hC_mass hC_res hC_fld hC_cnt
  obtain ⟨C_pair_patch, hC_pair_patch, hpair_patch⟩ :=
    patch_pairBudget_le M η hη hδ hsep hrδ hb hrb C_mass C_res C_fld C_cnt
      hC_mass hC_res hC_fld hC_cnt
  obtain ⟨B_nuc, hB_nuc, hBnuc_bound⟩ := ground_nuclear_field_bound M η
  obtain ⟨b_self, hb_self, hshort_data⟩ := short_kernel_uniform_data Λ η hη hδ hsep hrδ
    (show 4 * r_η < 4 * r_η + 1 by linarith) newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)
  let V_b : ℝ := volume.real (closedBall (0 : Phys) b)
  have hVb_nn : 0 ≤ V_b := measureReal_nonneg
  let C_fld_patch : ℝ :=
    3 * C_fld + (12 * Real.pi * b_self + 3 * B_nuc ^ 2 * V_b) * C_mass ^ 2
  let C_cnt_patch : ℝ := (4913 : ℝ) ^ 4 * C_cnt 4
  let K_rest : ℝ := polyGridConst (b / 2) r_η * C_fld
  let K_tag : ℝ := polyGridConst (b / 2) r_η * C_cnt 1
  let K_kin : ℝ := polyGridConst (b / 2) 0 * C_wkin
  let K_fld : ℝ := polyGridConst (b / 2) r_η * C_fld_patch
  let K_cnt : ℝ := V_b * (polyGridConst (b / 2) r_η * C_cnt_patch)
  let K_pair : ℝ := polyGridConst ((b / 2) / 8) 0 * C_pair_patch
  let C_bud : ℝ := K_rest + K_tag + (K_kin + K_fld + K_cnt + K_pair)
  have hK_rest_nn : 0 ≤ K_rest := mul_nonneg (polyGridConst_nonneg hbh r_η) hC_fld
  have hK_tag_nn : 0 ≤ K_tag := mul_nonneg (polyGridConst_nonneg hbh r_η) (hC_cnt 1)
  have hK_kin_nn : 0 ≤ K_kin := mul_nonneg (polyGridConst_nonneg hbh 0) hC_wkin
  have hC_fld_patch_nn : 0 ≤ C_fld_patch := by
    dsimp [C_fld_patch]
    positivity
  have hK_fld_nn : 0 ≤ K_fld := mul_nonneg (polyGridConst_nonneg hbh r_η) hC_fld_patch_nn
  have hC_cnt_patch_nn : 0 ≤ C_cnt_patch :=
    mul_nonneg (pow_nonneg (by norm_num) 4) (hC_cnt 4)
  have hK_cnt_nn : 0 ≤ K_cnt :=
    mul_nonneg hVb_nn (mul_nonneg (polyGridConst_nonneg hbh r_η) hC_cnt_patch_nn)
  have hK_pair_nn : 0 ≤ K_pair := mul_nonneg (polyGridConst_nonneg hb16 0) hC_pair_patch
  have hC_bud_nn : 0 ≤ C_bud := by
    dsimp [C_bud]
    positivity
  refine ⟨C_bud, hC_bud_nn, ?_⟩
  intro D hD l hl E c z hfit hinp
  let S := Λ.supercell l hl
  let n := spectators M l
  let N := M.q * l ^ 3
  have hN : N = n + 1 := particles_succ M hl
  let z₀ : Cell := cellPoint S c
  have h1D3_nn : 0 ≤ 1 + D ^ 3 := by positivity
  -- Grid 1 (`h = b / 2`, `r₀ = r_η`) covering `closedBall 0 (2 * D + r_η)` and `radialCoreBall S c (2 * D + r_η)`
  let m₁ : ℕ := ⌈(2 * D + r_η) / (b / 2)⌉₊
  let ι₁ := Fin 3 → Fin (2 * m₁ + 1)
  let g₁ (j : ι₁) : Phys := budgetGrid (b / 2) m₁ j
  have hcard₁ : (Fintype.card ι₁ : ℝ) ≤ polyGridConst (b / 2) r_η * (1 + D ^ 3) :=
    grid_card_le_of_nonneg hbh hr_nn hD
  have hcover_ball₁ : closedBall (0 : Phys) (2 * D + r_η) ⊆ ⋃ j : ι₁, closedBall (g₁ j) b := by
    have hc := closedBall_subset_grid (0 : Phys) (2 * D + r_η) hbh
    simpa only [zero_add, show 2 * (b / 2) = b by ring] using hc
  have hcover_rad₁ :
      radialCoreBall S c (2 * D + r_η) ⊆ ⋃ j : ι₁, radialCoreBall S (c + g₁ j) b := by
    have hc := radialCoreBall_subset_grid S c (2 * D + r_η) hbh
    rwa [show 2 * (b / 2) = b by ring] at hc
  -- 1. `restoredField_le`
  have hrestored_le :
      (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 (2 * D + r_η))
            (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)))
          ∂jetTagConfigLaw S hN z₀ z) ≤
        ENNReal.ofReal (K_rest * (1 + D ^ 3)) := by
    have hpt (x : SectorConfig N) :
        WardShell.fieldEnergy (closedBall 0 (2 * D + r_η))
            (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) ≤
          (1 : ℝ) * ∑ j : ι₁, WardShell.fieldEnergy (closedBall (g₁ j) b)
            (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) := by
      rw [one_mul]
      have hf_cont : Continuous (fun w : Phys =>
          ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2) := by
        have hchart_cont : Continuous fun w : Phys => toCell (toCoord S c + toCoord S w) := by
          have hred : Continuous (toCoord S) :=
            (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
          exact (continuous_pi fun d => (AddCircle.continuous_mk' (1 : ℝ)).comp
            (continuous_apply d)).comp (continuous_const.add hred)
        have hEq : (fun w : Phys =>
              ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2) =
            fun w =>
              ‖neutralField S E.cell.green η (chargeList M hl x)
                (toCell (toCoord S c + toCoord S w))‖ ^ 2 := by
          funext w
          change ‖gradient (fun r => smearedPotential S E.cell.green η (chargeList M hl x)
            (toCell (toCoord S c + toCoord S r))) w‖ ^ 2 = _
          rw [smeared_chart_gradient S E.cell.green_eq η (chargeList M hl x) (toCoord S c) w,
            norm_neg]
        rw [hEq]
        exact ((neutralField_continuous S E.cell.green_eq η _).comp hchart_cont).norm.pow 2
      exact setIntegral_closedBall_le_sum_of_cover hcover_ball₁
        (fun w => ‖gradient (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)) w‖ ^ 2)
        hf_cont (fun _ => sq_nonneg _)
    calc (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 (2 * D + r_η))
            (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)))
          ∂jetTagConfigLaw S hN z₀ z)
        ≤ ∫⁻ x, ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₁,
            WardShell.fieldEnergy (closedBall (g₁ j) b)
              (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)))
          ∂jetTagConfigLaw S hN z₀ z :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
      _ ≤ ENNReal.ofReal ((1 : ℝ) * ((Fintype.card ι₁ : ℝ) * C_fld)) :=
          lintegral_ofReal_mul_sum_le _ zero_le_one
            (fun j x => WardShell.fieldEnergy (closedBall (g₁ j) b)
              (smearChart S E.cell.green η (chargeList M hl x) (toCoord S c)))
            (fun j => fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c (g₁ j) b)
            (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
            (fun j => hinp.patch_restoredField_le (g₁ j))
      _ ≤ ENNReal.ofReal (K_rest * (1 + D ^ 3)) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_right hcard₁ hC_fld
          dsimp [K_rest]
          linarith
  -- 2. `taggedCount_le`
  have htaggedCount_le :
      (∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall S c (2 * D + r_η)) x)
          ∂jetTagConfigLaw S hN z₀ z) ≤
        ENNReal.ofReal (K_tag * (1 + D ^ 3)) := by
    have hpatch_tag (j : ι₁) :
        (∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall S (c + g₁ j) b) x)
          ∂jetTagConfigLaw S hN z₀ z) ≤ ENNReal.ofReal (C_cnt 1) := by
      let U_j := radialCoreBall S (c + g₁ j) b
      have hUj_meas : MeasurableSet U_j := measurableSet_radialCoreBall S (c + g₁ j) b
      rw [lintegral_jetTagConfigLaw_eq_tsum hN z₀ z
        (measurable_taggedCount hUj_meas).ennreal_ofReal]
      calc (∑' k : ℕ, ∑ σ : Fin 2,
            ∫⁻ q, ENNReal.ofReal (‖columnSlice z k σ q‖ ^ 2) *
              ENNReal.ofReal (taggedCount U_j (tagJoin hN ((z₀, σ), q)))
              ∂fermionConfigMeasure S n)
          ≤ ∑' k : ℕ, ∑ σ : Fin 2,
              ∫⁻ q, ENNReal.ofReal (‖columnSlice z k σ q‖ ^ 2) *
                ENNReal.ofReal (((1 + taggedCount U_j q : ℝ) ^ 1))
                ∂fermionConfigMeasure S n := by
            refine tsum_le_tsum fun k => Finset.sum_le_sum fun σ _ =>
              lintegral_mono fun q => mul_le_mul_of_nonneg_left ?_ bot_le
            rw [pow_one]
            exact ENNReal.ofReal_le_ofReal (taggedCount_tagJoin_le hN U_j z₀ σ q)
        _ = ∫⁻ q, ENNReal.ofReal (((1 + taggedCount U_j q : ℝ) ^ 1)) ∂jetColumnLaw S z :=
            (lintegral_jetColumnLaw_eq_tsum z
              ((((measurable_taggedCount hUj_meas).const_add 1).pow_const 1).ennreal_ofReal)).symm
        _ ≤ ENNReal.ofReal (C_cnt 1) :=
            lintegral_patch_count_moment_jetColumnLaw_le hinp 1 (c + g₁ j)
    calc (∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall S c (2 * D + r_η)) x)
          ∂jetTagConfigLaw S hN z₀ z)
        ≤ ∫⁻ x, ENNReal.ofReal
            ((1 : ℝ) * ∑ j : ι₁, taggedCount (radialCoreBall S (c + g₁ j) b) x)
          ∂jetTagConfigLaw S hN z₀ z := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          rw [one_mul]
          exact (LocalBudget.taggedCount_mono hcover_rad₁ x).trans
            (LocalBudget.taggedCount_iUnion_le (fun j => radialCoreBall S (c + g₁ j) b) x)
      _ ≤ ENNReal.ofReal ((1 : ℝ) * ((Fintype.card ι₁ : ℝ) * C_cnt 1)) :=
          lintegral_ofReal_mul_sum_le _ zero_le_one
            (fun j x => taggedCount (radialCoreBall S (c + g₁ j) b) x)
            (fun j => measurable_taggedCount (measurableSet_radialCoreBall S (c + g₁ j) b))
            (fun j x => LocalBudget.taggedCount_nonneg _ x)
            hpatch_tag
      _ ≤ ENNReal.ofReal (K_tag * (1 + D ^ 3)) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_right hcard₁ (hC_cnt 1)
          dsimp [K_tag]
          linarith
  -- 3a. `jetColumnKineticBudget` on `radialCoreBall S c (2 * D)`
  have hkin_total_le :
      jetColumnKineticBudget S (radialCoreBall S c (2 * D)) z ≤
        ENNReal.ofReal (K_kin * (1 + D ^ 3)) := by
    let m₀ : ℕ := ⌈(2 * D + 0) / (b / 2)⌉₊
    let ι₀ := Fin 3 → Fin (2 * m₀ + 1)
    let U₀ (j : ι₀) : Set Cell := radialCoreBall S (c + budgetGrid (b / 2) m₀ j) b
    have hcard₀ : (Fintype.card ι₀ : ℝ) ≤ polyGridConst (b / 2) 0 * (1 + D ^ 3) :=
      grid_card_le_of_nonneg hbh le_rfl hD
    have hcover₀ : radialCoreBall S c (2 * D) ⊆ ⋃ j : ι₀, U₀ j := by
      have hc := radialCoreBall_subset_grid S c (2 * D + 0) hbh
      simpa only [add_zero, show 2 * (b / 2) = b by ring] using hc
    calc jetColumnKineticBudget S (radialCoreBall S c (2 * D)) z
        ≤ ∑' k : ℕ, ∑ σ : Fin 2, ∑ j : ι₀, kineticBudget S (U₀ j) (columnSlice z k σ) :=
          tsum_le_tsum fun k => Finset.sum_le_sum fun σ _ =>
            kineticBudget_le_sum S U₀
              (fun j => measurableSet_radialCoreBall S _ b) hcover₀ (columnSlice z k σ)
      _ = ∑ j : ι₀, jetColumnKineticBudget S (U₀ j) z := by
          have hswap_k (k : ℕ) :
              (∑ σ : Fin 2, ∑ j : ι₀, kineticBudget S (U₀ j) (columnSlice z k σ)) =
                ∑ j : ι₀, ∑ σ : Fin 2, kineticBudget S (U₀ j) (columnSlice z k σ) :=
            Finset.sum_comm
          simp_rw [hswap_k]
          exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
      _ ≤ ∑ _j : ι₀, ENNReal.ofReal C_wkin :=
          Finset.sum_le_sum fun j _ =>
            (hwkin l hl E c (c + budgetGrid (b / 2) m₀ j) z hfit hinp).1
      _ = ENNReal.ofReal ((Fintype.card ι₀ : ℝ) * C_wkin) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K_kin * (1 + D ^ 3)) :=
          ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_right hcard₀ hC_wkin
            dsimp [K_kin]
            linarith)
  -- 3b. `fieldBudget` upper bound on `closedBall 0 (2 * D + r_η)` via fixed `b`-balls `closedBall (g₁ j) b`
  have hK0_le : symmetricSmearPair S E.cell.green η 0 ≤ b_self :=
    (hshort_data l hl E.cell.green E.cell.green_eq).1
  let fldPatchUpper (j : ι₁) (q : SectorConfig n) : ℝ :=
    3 * WardShell.fieldEnergy (closedBall (g₁ j) b)
        (smearChart S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S c)) +
      (12 * Real.pi * b_self + 3 * B_nuc ^ 2 * V_b)
  have hfldPatchUpper_meas (j : ι₁) : Measurable (fldPatchUpper j) :=
    (((fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c (g₁ j) b).comp
      ((tagJoin hN).measurable.comp (measurable_const.prodMk measurable_id))).const_mul 3).add
      measurable_const
  have hfldPatchUpper_nn (j : ι₁) (q : SectorConfig n) : 0 ≤ fldPatchUpper j q := by
    have hf0 : 0 ≤ WardShell.fieldEnergy (closedBall (g₁ j) b)
        (smearChart S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S c)) :=
      integral_nonneg fun _ => sq_nonneg _
    dsimp [fldPatchUpper]
    positivity
  have hfld_pt (q : SectorConfig n) :
      fieldBudget S E.cell.green η c (closedBall 0 (2 * D + r_η)) q ≤
        (1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q := by
    rw [one_mul]
    have hf_cont : Continuous (fun w : Phys =>
        ‖gradient (smearChart S E.cell.green η (electronCharges q) (toCoord S c)) w‖ ^ 2) := by
      have hchart_cont : Continuous fun w : Phys => toCell (toCoord S c + toCoord S w) := by
        have hred : Continuous (toCoord S) :=
          (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
        exact (continuous_pi fun d => (AddCircle.continuous_mk' (1 : ℝ)).comp
          (continuous_apply d)).comp (continuous_const.add hred)
      have hEq : (fun w : Phys =>
            ‖gradient (smearChart S E.cell.green η (electronCharges q) (toCoord S c)) w‖ ^ 2) =
          fun w =>
            ‖neutralField S E.cell.green η (electronCharges q)
              (toCell (toCoord S c + toCoord S w))‖ ^ 2 := by
        funext w
        change ‖gradient (fun r => smearedPotential S E.cell.green η (electronCharges q)
          (toCell (toCoord S c + toCoord S r))) w‖ ^ 2 = _
        rw [smeared_chart_gradient S E.cell.green_eq η (electronCharges q) (toCoord S c) w,
          norm_neg]
      rw [hEq]
      exact ((neutralField_continuous S E.cell.green_eq η _).comp hchart_cont).norm.pow 2
    have hcov_sum : fieldBudget S E.cell.green η c (closedBall 0 (2 * D + r_η)) q ≤
        ∑ j : ι₁, fieldBudget S E.cell.green η c (closedBall (g₁ j) b) q :=
      setIntegral_closedBall_le_sum_of_cover hcover_ball₁
        (fun w => ‖gradient (smearChart S E.cell.green η (electronCharges q) (toCoord S c)) w‖ ^ 2)
        hf_cont (fun _ => sq_nonneg _)
    refine hcov_sum.trans (Finset.sum_le_sum fun j _ => ?_)
    have hcomp := fieldBudget_le_restoredField_tagJoin M η E
      (hBnuc_bound l hl E.cell.green E.cell.green_eq) c (isCompact_closedBall (g₁ j) b) z₀ 0 q
    have hself := single_source_fieldEnergy_le_of_chartFits (R := b) hfit (by linarith)
      E.cell.green_eq η (-1) z₀ (toCoord S c) (g₁ j)
    have hvol : volume.real (closedBall (g₁ j) b) = V_b := by
      simp only [V_b, Measure.real, Measure.addHaar_closedBall_center]
    rw [hvol] at hcomp
    dsimp only [fldPatchUpper]
    nlinarith [Real.pi_pos, hK0_le]
  have hfldPatch_int_le (j : ι₁) :
      (∫⁻ q, ENNReal.ofReal (fldPatchUpper j q) ∂jetColumnLaw S z) ≤
        ENNReal.ofReal C_fld_patch := by
    let F_j (q : SectorConfig n) : ℝ :=
      WardShell.fieldEnergy (closedBall (g₁ j) b)
        (smearChart S E.cell.green η (chargeList M hl (tagJoin hN ((z₀, 0), q))) (toCoord S c))
    have hFj_meas : Measurable F_j :=
      (fieldEnergy_measurable_chargeList M η hl E.cell.green_eq c (g₁ j) b).comp
        ((tagJoin hN).measurable.comp (measurable_const.prodMk measurable_id))
    have hsplit (q : SectorConfig n) :
        ENNReal.ofReal (fldPatchUpper j q) =
          ENNReal.ofReal 3 * ENNReal.ofReal (F_j q) +
            ENNReal.ofReal (12 * Real.pi * b_self + 3 * B_nuc ^ 2 * V_b) := by
      have hf0 : 0 ≤ F_j q := integral_nonneg fun _ => sq_nonneg _
      dsimp only [fldPatchUpper, F_j]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    simp_rw [hsplit]
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ hFj_meas.ennreal_ofReal]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left
        (lintegral_patch_restoredField_jetColumnLaw_le hinp (g₁ j)) bot_le)
      (lintegral_const_jetColumnLaw_le z (by positivity) hinp.norm_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hfld_upper_int_le :
      (∫⁻ q, ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q) ∂jetColumnLaw S z) ≤
        ENNReal.ofReal (K_fld * (1 + D ^ 3)) := by
    refine (lintegral_ofReal_mul_sum_le _ zero_le_one fldPatchUpper hfldPatchUpper_meas
      hfldPatchUpper_nn hfldPatch_int_le).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_right hcard₁ hC_fld_patch_nn
    dsimp [K_fld]
    linarith
  -- 3c. `countBudget` upper bound on `closedBall 0 (2 * D + r_η)` at count radius `5 * r_η`
  let cntPatchUpper (j : ι₁) (q : SectorConfig n) : ℝ :=
    ((1 + taggedCount (radialCoreBall S (c + g₁ j) (4 * b)) q : ℝ) ^ 4)
  have hcntPatchUpper_meas (j : ι₁) : Measurable (cntPatchUpper j) :=
    (((measurable_taggedCount (measurableSet_radialCoreBall S (c + g₁ j) (4 * b))).const_add
      1).pow_const 4)
  have hcntPatchUpper_nn (j : ι₁) (q : SectorConfig n) : 0 ≤ cntPatchUpper j q :=
    pow_nonneg
      (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S (c + g₁ j) (4 * b)) q]) 4
  have hcnt_pt (q : SectorConfig n) :
      countBudget S c (closedBall 0 (2 * D + r_η)) (5 * r_η) q ≤
        V_b * ∑ j : ι₁, cntPatchUpper j q := by
    let F_ind : Phys → ℝ := fun v =>
      ∑ j : ι₁, (closedBall (g₁ j) b).indicator (fun _ => cntPatchUpper j q) v
    have heach (j : ι₁) :
        Integrable ((closedBall (g₁ j) b).indicator fun _ : Phys => cntPatchUpper j q) volume :=
      (integrableOn_const (isCompact_closedBall (g₁ j) b).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hFi : Integrable F_ind volume := integrable_finsetSum _ fun j _ => heach j
    have hF_nn (v : Phys) : 0 ≤ F_ind v :=
      Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hcntPatchUpper_nn j q) v
    have hdom : ∀ v ∈ closedBall (0 : Phys) (2 * D + r_η),
        taggedCount (radialCoreBall S (c + v) (5 * r_η)) q ^ 2 ≤ F_ind v := by
      intro v hv
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover_ball₁ hv)
      have hsub : radialCoreBall S (c + v) (5 * r_η) ⊆
          radialCoreBall S (c + g₁ j) (4 * b) :=
        radialCoreBall_mono S (by
          rw [dist_add_left]
          linarith [mem_closedBall.mp hj])
      have hN_le : taggedCount (radialCoreBall S (c + v) (5 * r_η)) q ≤
          1 + taggedCount (radialCoreBall S (c + g₁ j) (4 * b)) q := by
        linarith [LocalBudget.taggedCount_mono hsub q]
      have hsq_le_4 : taggedCount (radialCoreBall S (c + v) (5 * r_η)) q ^ 2 ≤
          cntPatchUpper j q := by
        have h1 : 1 ≤ 1 + taggedCount (radialCoreBall S (c + g₁ j) (4 * b)) q := by
          linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S (c + g₁ j) (4 * b)) q]
        have hp2 := pow_le_pow_left₀
          (LocalBudget.taggedCount_nonneg (radialCoreBall S (c + v) (5 * r_η)) q) hN_le 2
        exact hp2.trans (pow_le_pow_right₀ h1 (by norm_num))
      calc taggedCount (radialCoreBall S (c + v) (5 * r_η)) q ^ 2
          ≤ cntPatchUpper j q := hsq_le_4
        _ = (closedBall (g₁ j) b).indicator (fun _ => cntPatchUpper j q) v :=
            (indicator_of_mem hj (fun _ => cntPatchUpper j q)).symm
        _ ≤ F_ind v :=
            Finset.single_le_sum
              (f := fun k => (closedBall (g₁ k) b).indicator (fun _ => cntPatchUpper k q) v)
              (fun k _ => indicator_nonneg (fun _ _ => hcntPatchUpper_nn k q) v)
              (Finset.mem_univ j)
    calc countBudget S c (closedBall 0 (2 * D + r_η)) (5 * r_η) q
        = ∫ v in closedBall 0 (2 * D + r_η),
            taggedCount (radialCoreBall S (c + v) (5 * r_η)) q ^ 2 := rfl
      _ ≤ ∫ v in closedBall 0 (2 * D + r_η), F_ind v :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hFi.integrableOn
            ((ae_restrict_iff' measurableSet_closedBall).mpr (ae_of_all _ hdom))
      _ ≤ ∫ v, F_ind v := setIntegral_le_integral hFi (ae_of_all _ hF_nn)
      _ = ∑ j : ι₁, volume.real (closedBall (g₁ j) b) * cntPatchUpper j q := by
          rw [integral_finsetSum _ fun j _ => heach j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ = V_b * ∑ j : ι₁, cntPatchUpper j q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show volume.real (closedBall (g₁ j) b) = V_b by
            simp only [V_b, Measure.real, Measure.addHaar_closedBall_center]]
  have hcntPatch_int_le (j : ι₁) :
      (∫⁻ q, ENNReal.ofReal (cntPatchUpper j q) ∂jetColumnLaw S z) ≤
        ENNReal.ofReal C_cnt_patch := by
    have hcnt_bdd (q : SectorConfig n) : cntPatchUpper j q ≤ (1 + (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀
        (by linarith [LocalBudget.taggedCount_nonneg (radialCoreBall S (c + g₁ j) (4 * b)) q])
        (by linarith [LocalBudget.taggedCount_le_card (radialCoreBall S (c + g₁ j) (4 * b)) q])
        4
    rw [lintegral_jetColumnLaw_eq_ofReal_columnIntegral z (hcntPatchUpper_meas j)
      (hcntPatchUpper_nn j) hcnt_bdd]
    exact ENNReal.ofReal_le_ofReal (patch_four_mul_count4_le hb hinp (c + g₁ j))
  have hcnt_upper_int_le :
      (∫⁻ q, ENNReal.ofReal (V_b * ∑ j : ι₁, cntPatchUpper j q) ∂jetColumnLaw S z) ≤
        ENNReal.ofReal (K_cnt * (1 + D ^ 3)) := by
    refine (lintegral_ofReal_mul_sum_le _ hVb_nn cntPatchUpper hcntPatchUpper_meas
      hcntPatchUpper_nn hcntPatch_int_le).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_right hcard₁ hC_cnt_patch_nn
    have h2 := mul_le_mul_of_nonneg_left h1 hVb_nn
    calc V_b * ((Fintype.card ι₁ : ℝ) * C_cnt_patch)
        ≤ V_b * (polyGridConst (b / 2) r_η * (1 + D ^ 3) * C_cnt_patch) := h2
      _ = K_cnt * (1 + D ^ 3) := by dsimp [K_cnt]; ring
  -- 3d. `pairBudget` upper bound on `radialCoreBall S c (2 * D)` via `(b / 2) / 4`-balls
  let m₂ : ℕ := ⌈(2 * D + 0) / ((b / 2) / 8)⌉₊
  let ι₂ := Fin 3 → Fin (2 * m₂ + 1)
  let U₂ (j : ι₂) : Set Cell := radialCoreBall S (c + budgetGrid ((b / 2) / 8) m₂ j) ((b / 2) / 4)
  have hcard₂ : (Fintype.card ι₂ : ℝ) ≤ polyGridConst ((b / 2) / 8) 0 * (1 + D ^ 3) :=
    grid_card_le_of_nonneg hb16 le_rfl hD
  have hcover₂ : radialCoreBall S c (2 * D) ⊆ ⋃ j : ι₂, U₂ j := by
    have hc := radialCoreBall_subset_grid S c (2 * D + 0) hb16
    simpa only [add_zero, show 2 * ((b / 2) / 8) = (b / 2) / 4 by ring] using hc
  have hpair_pt (q : SectorConfig n) :
      pairBudget S η (radialCoreBall S c (2 * D)) q ≤
        (1 : ℝ) * ∑ j : ι₂, pairBudget S η (U₂ j) q := by
    rw [one_mul]
    exact pairBudget_le_sum S η U₂ hcover₂ q
  have hpair_upper_int_le :
      (∫⁻ q, ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₂, pairBudget S η (U₂ j) q) ∂jetColumnLaw S z) ≤
        ENNReal.ofReal (K_pair * (1 + D ^ 3)) := by
    refine (lintegral_ofReal_mul_sum_le _ zero_le_one
      (fun j q => pairBudget S η (U₂ j) q)
      (fun j => measurable_pairBudget S η hη (measurableSet_radialCoreBall S _ _))
      (fun j q => pairBudget_nonneg S η (U₂ j) q)
      (fun j => hpair_patch l hl E c (c + budgetGrid ((b / 2) / 8) m₂ j) z hfit hinp)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_right hcard₂ hC_pair_patch
    dsimp [K_pair]
    linarith
  -- 3e. Combine `T_O + F_O + Q_O + P_O ≤ C_bud * (1 + D ^ 3)` and all three `JetUnnormalizedBudgets` fields!
  have hlocal_int_le :
      (∫⁻ q, ENNReal.ofReal (jetLocalBudget S E.cell.green η c (2 * D) r_η q)
          ∂jetColumnLaw S z) ≤
        ENNReal.ofReal ((K_fld + K_cnt + K_pair) * (1 + D ^ 3)) := by
    have hm_fld : Measurable fun q : SectorConfig n =>
        ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q) :=
      ((Finset.measurable_sum _ fun j _ => hfldPatchUpper_meas j).const_mul 1).ennreal_ofReal
    have hm_cnt : Measurable fun q : SectorConfig n =>
        ENNReal.ofReal (V_b * ∑ j : ι₁, cntPatchUpper j q) :=
      ((Finset.measurable_sum _ fun j _ => hcntPatchUpper_meas j).const_mul V_b).ennreal_ofReal
    have hpt_all (q : SectorConfig n) :
        ENNReal.ofReal (jetLocalBudget S E.cell.green η c (2 * D) r_η q) ≤
          ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q) +
            ENNReal.ofReal (V_b * ∑ j : ι₁, cntPatchUpper j q) +
            ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₂, pairBudget S η (U₂ j) q) := by
      unfold jetLocalBudget
      have hf_nn : 0 ≤ (1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q :=
        mul_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hfldPatchUpper_nn j q)
      have hc_nn : 0 ≤ V_b * ∑ j : ι₁, cntPatchUpper j q :=
        mul_nonneg hVb_nn (Finset.sum_nonneg fun j _ => hcntPatchUpper_nn j q)
      have hp_nn : 0 ≤ (1 : ℝ) * ∑ j : ι₂, pairBudget S η (U₂ j) q :=
        mul_nonneg zero_le_one (Finset.sum_nonneg fun j _ => pairBudget_nonneg S η (U₂ j) q)
      rw [← ENNReal.ofReal_add hf_nn hc_nn, ← ENNReal.ofReal_add (add_nonneg hf_nn hc_nn) hp_nn]
      exact ENNReal.ofReal_le_ofReal
        (add_le_add (add_le_add (hfld_pt q) (hcnt_pt q)) (hpair_pt q))
    calc (∫⁻ q, ENNReal.ofReal (jetLocalBudget S E.cell.green η c (2 * D) r_η q)
            ∂jetColumnLaw S z)
        ≤ ∫⁻ q,
            (ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q) +
              ENNReal.ofReal (V_b * ∑ j : ι₁, cntPatchUpper j q) +
              ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₂, pairBudget S η (U₂ j) q))
            ∂jetColumnLaw S z :=
          lintegral_mono hpt_all
      _ = (∫⁻ q, ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q) ∂jetColumnLaw S z) +
          (∫⁻ q, ENNReal.ofReal (V_b * ∑ j : ι₁, cntPatchUpper j q) ∂jetColumnLaw S z) +
          (∫⁻ q, ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₂, pairBudget S η (U₂ j) q) ∂jetColumnLaw S z) := by
          have hm_fld_cnt : Measurable fun q : SectorConfig n =>
              ENNReal.ofReal ((1 : ℝ) * ∑ j : ι₁, fldPatchUpper j q) +
                ENNReal.ofReal (V_b * ∑ j : ι₁, cntPatchUpper j q) :=
            hm_fld.add hm_cnt
          rw [lintegral_add_left hm_fld_cnt, lintegral_add_left hm_fld]
      _ ≤ ENNReal.ofReal (K_fld * (1 + D ^ 3)) +
          ENNReal.ofReal (K_cnt * (1 + D ^ 3)) +
          ENNReal.ofReal (K_pair * (1 + D ^ 3)) :=
          add_le_add (add_le_add hfld_upper_int_le hcnt_upper_int_le) hpair_upper_int_le
      _ = ENNReal.ofReal ((K_fld + K_cnt + K_pair) * (1 + D ^ 3)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hK_fld_nn h1D3_nn) (mul_nonneg hK_cnt_nn h1D3_nn),
            ← ENNReal.ofReal_add
              (add_nonneg (mul_nonneg hK_fld_nn h1D3_nn) (mul_nonneg hK_cnt_nn h1D3_nn))
              (mul_nonneg hK_pair_nn h1D3_nn)]
          congr 1
          ring
  have hcombined_le :
      jetColumnKineticBudget S (radialCoreBall S c (2 * D)) z +
        (∫⁻ q, ENNReal.ofReal (jetLocalBudget S E.cell.green η c (2 * D) r_η q)
          ∂jetColumnLaw S z) ≤
        ENNReal.ofReal (C_bud * (1 + D ^ 3)) := by
    calc jetColumnKineticBudget S (radialCoreBall S c (2 * D)) z +
          (∫⁻ q, ENNReal.ofReal (jetLocalBudget S E.cell.green η c (2 * D) r_η q)
            ∂jetColumnLaw S z)
        ≤ ENNReal.ofReal (K_kin * (1 + D ^ 3)) +
          ENNReal.ofReal ((K_fld + K_cnt + K_pair) * (1 + D ^ 3)) :=
          add_le_add hkin_total_le hlocal_int_le
      _ = ENNReal.ofReal ((K_kin + K_fld + K_cnt + K_pair) * (1 + D ^ 3)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hK_kin_nn h1D3_nn)
            (mul_nonneg (add_nonneg (add_nonneg hK_fld_nn hK_cnt_nn) hK_pair_nn) h1D3_nn)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (C_bud * (1 + D ^ 3)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (by dsimp [C_bud]; linarith [hK_rest_nn, hK_tag_nn]) h1D3_nn)
  exact
    { combined_p1_le := hcombined_le
      restoredField_le := hrestored_le.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (by dsimp [C_bud]; linarith [hK_tag_nn, hK_kin_nn, hK_fld_nn, hK_cnt_nn, hK_pair_nn])
          h1D3_nn))
      taggedCount_le := htaggedCount_le.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (by dsimp [C_bud]; linarith [hK_rest_nn, hK_kin_nn, hK_fld_nn, hK_cnt_nn, hK_pair_nn])
          h1D3_nn)) }

example : masked_column_budgets_of_patch_inputs_statement :=
  masked_column_budgets_of_patch_inputs

end ThermalCrystals.Ground.FieldWeightedJets
