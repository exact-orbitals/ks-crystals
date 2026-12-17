import ThermalCrystals.Ground.FieldWeightedJetMaskAndEval
import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.ColdWeightedHessianAbsorption
import ThermalCrystals.Ground.GroundFieldBudget
import ThermalCrystals.Ground.GroundLocalBudgetField
import ThermalCrystals.BoundaryPeriodicGreen
import ThermalCrystals.GibbsFarField

/-!
# Unique-tag outer-tube reduction, `α = 0` count base, and the single-charge self-field bound

Implementation of the unique-tag part inside
`ThermalCrystals.Ground.FieldWeightedJets`:

1. **Combinatorial unique-tag inequality:**
   - `unique_tag_subsingleton`, `unique_tag_card_le_one`,
     `unique_tag_indicator_linear_sum_le_one`, `unique_tag_indicator_sum_le_one`:
     whenever `U_tag ⊆ U_hole`, at most one slot `i` can lie in `U_tag` while all other slots
     `j ≠ i` lie outside `U_hole`, so `∑ i, 1_{U_tag}(X i) * (w i)² ≤ 1` for every `[0, 1]`-valued
     slot weight family `w` vanishing when another particle enters `U_hole`.
2. **Column-to-ensemble expectation transfer & `α = 0` translated count moment base:**
   - `unique_tag_column_lintegral_le_configurationLaw`: cancels the factor `N = M.q * l³` in
     `‖E.column‖²` on `closedBall c r_tag` when multiplied by any spectator gate `θ : Rep n`
     (`0 ≤ θ ≤ 1`, vanishing when `taggedCount (radialCoreBall S c r_hole) q ≠ 0` for
     `r_tag ≤ r_hole`), bounding the outer-tube column integral of any permutation-invariant
     `N`-electron observable directly by its expectation under `E.configurationLaw`.
   - `outerTube_base_count_moment_bound`: uniform `α = 0` translated count moments
     (`∀ r_win p y₀`) directly from
3. **Uniform single-charge self-field bound:**
   - `uniform_singleCharge_fieldEnergy_le`: uniform `l`-independent `L²` bound on the single-tag
     smeared self-field `[(-1, z₀)]` on `closedBall v₀ R` from `dirichletFieldEnergy_list`,
     `smear_pairing_list`, and `short_kernel_uniform_data`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport

open private greenProjection_openQuotient greenProjection_zero isOpen_greenOffPole
  greenProjection_eq_zero_iff from ThermalCrystals.GreenLocalRepresentative
open private eqOn_iter_physPartial_of_eqOn_open
  from ThermalCrystals.Ground.FieldWeightedJetStatements
open private continuous_cellPoint
  from ThermalCrystals.Ground.FieldWeightedJetMaskAndEval

/-! ## 1. Combinatorial unique-tag inequality -/

/-- Whenever `U_tag ⊆ U_hole`, at most one index `i : ι` can satisfy `X i ∈ U_tag` while all
other indices `j ≠ i` satisfy `X j ∉ U_hole`. -/
theorem unique_tag_subsingleton {ι α : Type*} (X : ι → α) {U_tag U_hole : Set α}
    (hsub : U_tag ⊆ U_hole) :
    {i : ι | X i ∈ U_tag ∧ ∀ j : ι, j ≠ i → X j ∉ U_hole}.Subsingleton := by
  intro i₁ hi₁ i₂ hi₂
  by_contra hne
  exact hi₁.2 i₂ (Ne.symm hne) (hsub hi₂.1)

/-- Finite-set cardinality form of `unique_tag_subsingleton`: the active unique-tag index set has
cardinality at most `1`. -/
theorem unique_tag_card_le_one {ι α : Type*} [Fintype ι] (X : ι → α)
    {U_tag U_hole : Set α} (hsub : U_tag ⊆ U_hole)
    [DecidablePred fun i : ι => X i ∈ U_tag ∧ ∀ j : ι, j ≠ i → X j ∉ U_hole] :
    (Finset.univ.filter fun i : ι => X i ∈ U_tag ∧ ∀ j : ι, j ≠ i → X j ∉ U_hole).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
  rw [Finset.mem_filter] at hi₁ hi₂
  exact unique_tag_subsingleton X hsub hi₁.2 hi₂.2

/-- Linear weight form of the combinatorial unique-tag inequality: if `U_tag ⊆ U_hole` and
`0 ≤ w i ≤ 1` vanishes whenever some `j ≠ i` lies in `U_hole`, then
`∑ i, 1_{U_tag}(X i) * w i ≤ 1`. -/
theorem unique_tag_indicator_linear_sum_le_one {ι α : Type*} [Fintype ι]
    (X : ι → α) {U_tag U_hole : Set α} (hsub : U_tag ⊆ U_hole)
    (w : ι → ℝ) (hw_mem : ∀ i : ι, 0 ≤ w i ∧ w i ≤ 1)
    (hw_zero : ∀ i : ι, (∃ j : ι, j ≠ i ∧ X j ∈ U_hole) → w i = 0) :
    ∑ i : ι, U_tag.indicator (fun _ => (1 : ℝ)) (X i) * w i ≤ 1 := by
  classical
  let S_act : Finset ι :=
    Finset.univ.filter fun i : ι => X i ∈ U_tag ∧ ∀ j : ι, j ≠ i → X j ∉ U_hole
  have hcard : S_act.card ≤ 1 := unique_tag_card_le_one X hsub
  have houtside : ∀ i : ι, i ∉ S_act →
      U_tag.indicator (fun _ => (1 : ℝ)) (X i) * w i = 0 := by
    intro i hi
    simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hXi : X i ∈ U_tag
    · have hex : ∃ j : ι, j ≠ i ∧ X j ∈ U_hole := by
        by_contra hno
        push Not at hno
        exact hi ⟨hXi, hno⟩
      rw [hw_zero i hex, mul_zero]
    · rw [indicator_of_notMem hXi, zero_mul]
  have hsum_eq :
      (∑ i : ι, U_tag.indicator (fun _ => (1 : ℝ)) (X i) * w i) =
        ∑ i ∈ S_act, U_tag.indicator (fun _ => (1 : ℝ)) (X i) * w i := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S_act) fun i _ hi => houtside i hi
  rw [hsum_eq]
  calc
    (∑ i ∈ S_act, U_tag.indicator (fun _ => (1 : ℝ)) (X i) * w i)
      ≤ ∑ _i ∈ S_act, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          rw [indicator_of_mem hi.2.1, one_mul]
          exact (hw_mem i).2
    _ = (S_act.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

/-- **Combinatorial unique-tag inequality:** if `U_tag ⊆ U_hole` and `0 ≤ w i ≤ 1`
vanishes whenever some `j ≠ i` satisfies `X j ∈ U_hole`, then
`∑ i, 1_{U_tag}(X i) * (w i)² ≤ 1`. -/
theorem unique_tag_indicator_sum_le_one {ι α : Type*} [Fintype ι]
    (X : ι → α) {U_tag U_hole : Set α} (hsub : U_tag ⊆ U_hole)
    (w : ι → ℝ) (hw_mem : ∀ i : ι, 0 ≤ w i ∧ w i ≤ 1)
    (hw_zero : ∀ i : ι, (∃ j : ι, j ≠ i ∧ X j ∈ U_hole) → w i = 0) :
    ∑ i : ι, U_tag.indicator (fun _ => (1 : ℝ)) (X i) * (w i) ^ 2 ≤ 1 :=
  unique_tag_indicator_linear_sum_le_one X hsub (fun i => (w i) ^ 2)
    (fun i => ⟨sq_nonneg _, by nlinarith [(hw_mem i).1, (hw_mem i).2]⟩)
    (fun i hex => by rw [hw_zero i hex, sq, zero_mul])

/-! ## 2. Outer-tube column-to-ensemble unique-tag transfer & `α = 0` count moment base -/

/-- Remove the tagged slot `tagSlot hN` from an `N`-electron configuration, recovering the
`n`-spectator configuration inverse to `tagJoin hN`. -/
def removeTagSlot {N n : ℕ} (hN : N = n + 1) (X : Fin N → Cell × Fin 2) :
    Fin n → Cell × Fin 2 :=
  ((tagJoin hN).symm X).2

private theorem removeTagSlot_tagJoin {N n : ℕ} (hN : N = n + 1)
    (u : Cell × Fin 2) (q : Fin n → Cell × Fin 2) :
    removeTagSlot hN (tagJoin hN (u, q)) = q := by
  unfold removeTagSlot
  rw [(tagJoin hN).symm_apply_apply]

private theorem measurable_removeTagSlot {N n : ℕ} (hN : N = n + 1) :
    Measurable (removeTagSlot hN) :=
  measurable_snd.comp (tagJoin hN).symm.measurable

private theorem exists_spectator_of_ne_tagSlot {N n : ℕ} (hN : N = n + 1)
    (X : Fin N → Cell × Fin 2) {k : Fin N} (hk : k ≠ tagSlot hN) :
    ∃ m : Fin n, removeTagSlot hN X m = X k := by
  let p := (tagJoin hN).symm X
  have hp : tagJoin hN p = X := (tagJoin hN).apply_symm_apply X
  rw [← hp, tagJoin_apply]
  have hk0 : Fin.cast hN k ≠ 0 := by
    intro h0
    apply hk
    unfold tagSlot
    rw [← h0, Fin.cast_cast, Fin.cast_refl]
    rfl
  obtain ⟨m, hm⟩ := Fin.exists_succ_eq.mpr hk0
  refine ⟨m, ?_⟩
  rw [← hm, Fin.cons_succ]
  rfl

private theorem taggedCount_ne_zero_of_mem {n : ℕ} {U : Set Cell}
    {q : Fin n → Cell × Fin 2} {m : Fin n} (hm : (q m).1 ∈ U) :
    taggedCount U q ≠ 0 := by
  classical
  intro h0
  unfold taggedCount regionTagCount at h0
  have hc : (Finset.univ.filter fun a : Fin n => (q a).1 ∈ U).card = 0 := by
    exact_mod_cast h0
  have hempty := Finset.card_eq_zero.mp hc
  have hmem : m ∈ Finset.univ.filter (fun a : Fin n => (q a).1 ∈ U) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty m hmem

private theorem mem_radialCoreBall_of_mem_closedBall (S : Lattice) {r : ℝ}
    {c x : Phys} (hx : x ∈ closedBall c r) :
    cellPoint S x ∈ radialCoreBall S c r :=
  ⟨x, hx, rfl⟩

private theorem radialCoreBall_mono {S : Lattice} (c : Phys) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    radialCoreBall S c r₁ ⊆ radialCoreBall S c r₂ := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, closedBall_subset_closedBall hr hv, rfl⟩

private theorem ae_columnMult_groundColumn_eNorm_sq {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (θ : Rep (spectators M l)) :
    ∀ᵐ u ∂cellMeasure (Λ.supercell l hl),
      ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
        ‖columnMult (Λ.supercell l hl) θ (E.column u) p‖ₑ ^ 2 =
          ENNReal.ofReal (E.weight p.1) * ((M.q * l ^ 3 : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal ((θ p.2.2) ^ 2) *
            ENNReal.ofReal
              (‖E.cell.ψ p.1 (tagJoin (particles_succ M hl) ((u, p.2.1), p.2.2))‖ ^ 2) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let N := M.q * l ^ 3
  let hN := particles_succ M hl
  have hslice := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable E.cell.ψ)
    (E.levelColumnFun_lintegral_lt_top E.cell.ψ)
  filter_upwards [hslice] with u hu
  have hcol_ae : (E.column u : ColumnIndex n → ℂ) =ᵐ[columnMeasure S n] E.columnFun u := by
    change (curryL2 (columnMeasure S n) (E.levelColumnFun E.cell.ψ) u : ColumnIndex n → ℂ) =ᵐ[_] _
    rw [curryL2_of_memLp hu]
    exact hu.coeFn_toLp
  filter_upwards [columnMult_ae θ (E.column u), hcol_ae] with p hm hc
  rw [hm, hc]
  change ‖(θ p.2.2 : ℂ) *
      ((Real.sqrt (E.weight p.1 * (N : ℕ)) : ℂ) *
        E.cell.ψ p.1 (tagJoin hN ((u, p.2.1), p.2.2)))‖ₑ ^ 2 = _
  rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
  have hsq :
      (|θ p.2.2| * (Real.sqrt (E.weight p.1 * (N : ℕ)) *
          ‖E.cell.ψ p.1 (tagJoin hN ((u, p.2.1), p.2.2))‖)) ^ 2 =
        E.weight p.1 * (N : ℝ) * (θ p.2.2) ^ 2 *
          ‖E.cell.ψ p.1 (tagJoin hN ((u, p.2.1), p.2.2))‖ ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs,
      Real.sq_sqrt (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _))]
    ring
  rw [hsq, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _))
      (sq_nonneg _)),
    ENNReal.ofReal_mul (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (E.weight_nonneg _), ENNReal.ofReal_natCast]

private theorem lintegral_slices_tagJoin {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    {G : (Fin N → Cell × Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, ∫⁻ z, G (tagJoin hN ((u, z.1), z.2))
        ∂(Measure.count.prod (fermionConfigMeasure S n)) ∂cellMeasure S =
      ∫⁻ X, G X ∂fermionConfigMeasure S N := by
  have hmp := measurePreserving_tagJoin S hN
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Cell) (β := Fin 2) (γ := Fin n → Cell × Fin 2))
      (((cellMeasure S).prod Measure.count).prod (fermionConfigMeasure S n))
      ((cellMeasure S).prod (Measure.count.prod (fermionConfigMeasure S n))) :=
    measurePreserving_prodAssoc (cellMeasure S) Measure.count (fermionConfigMeasure S n)
  have hGj : Measurable fun p : Cell × (Fin 2 × (Fin n → Cell × Fin 2)) =>
      G (tagJoin hN ((p.1, p.2.1), p.2.2)) :=
    hG.comp ((tagJoin hN).measurable.comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  rw [← hmp.lintegral_comp hG, ← lintegral_prod _ hGj.aemeasurable,
    ← hassoc.lintegral_comp hGj]
  rfl

/-- **Unique-tag outer-tube column-to-ensemble expectation inequality:**
for any permutation-invariant measurable observable `Φ : SectorConfig (M.q * l³) → ℝ≥0∞` and any
outer spectator gate `θ : Rep (spectators M l)` (`0 ≤ θ ≤ 1`) vanishing whenever a spectator enters
`radialCoreBall S c r_hole`, integrating over `x ∈ closedBall c r_tag` (`r_tag ≤ r_hole ≤ ρ`,
`ChartFits S ρ`) cancels the factor `N = M.q * l³` in `‖E.column‖²` and bounds the column integral
directly by `∫⁻ X, Φ X ∂E.configurationLaw`. -/
theorem unique_tag_column_lintegral_le_configurationLaw
    {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) {r_tag r_hole ρ : ℝ}
    (hr_le : r_tag ≤ r_hole) (hr_fit : r_hole ≤ ρ)
    (hFit : ChartFits (Λ.supercell l hl) ρ) (c : Phys)
    (θ : Rep (spectators M l))
    (hθ_mem : ∀ q, 0 ≤ θ q ∧ θ q ≤ 1)
    (hθ_zero : ∀ q,
      taggedCount (radialCoreBall (Λ.supercell l hl) c r_hole) q ≠ 0 → θ q = 0)
    {Φ : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞}
    (hΦ_meas : Measurable Φ)
    (hΦ_symm : ∀ (σ : Equiv.Perm (Fin (M.q * l ^ 3))) X, Φ (X ∘ σ) = Φ X) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let hN := particles_succ M hl
    (∫⁻ x in closedBall c r_tag,
        (∫⁻ p, Φ (tagJoin hN ((cellPoint S x, p.2.1), p.2.2)) *
            ‖columnMult S θ (E.column (cellPoint S x)) p‖ₑ ^ 2
          ∂columnMeasure S n)
      ∂(volume : Measure Phys)) ≤
      ∫⁻ X, Φ X ∂E.configurationLaw := by
  classical
  dsimp only
  let S := Λ.supercell l hl
  let n := spectators M l
  let N := M.q * l ^ 3
  let hN := particles_succ M hl
  rcases lt_or_ge r_tag 0 with hneg | hr_nn
  · rw [closedBall_eq_empty.mpr hneg, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  have hρ_nn : 0 ≤ ρ := hr_nn.trans (hr_le.trans hr_fit)
  let D := hardyChartRegion S (centredChart S c)
  have hD : MeasurableSet D := measurableSet_chartRegion S c
  have hmp : MeasurePreserving (chartPoint S c) (cellMeasure S) (volume.restrict D) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  have hsubD : closedBall c r_tag ⊆ D :=
    (closedBall_subset_closedBall (by linarith : r_tag ≤ 2 * ρ)).trans
      (closedBall_subset_chartRegion hFit c)
  let U_tag := radialCoreBall S c r_tag
  let U_hole := radialCoreBall S c r_hole
  have hU_tag_meas : MeasurableSet U_tag := measurableSet_radialCoreBall S c r_tag
  have hU_sub : U_tag ⊆ U_hole := radialCoreBall_mono c hr_le
  -- Inner integrand on `Cell`
  let J_cell : Cell → ℝ≥0∞ := fun u =>
    ∫⁻ p, Φ (tagJoin hN ((u, p.2.1), p.2.2)) *
      ‖columnMult S θ (E.column u) p‖ₑ ^ 2 ∂columnMeasure S n
  let J_raw : Cell → ℝ≥0∞ := fun u =>
    ∑' k : ℕ, ENNReal.ofReal (E.weight k) * (N : ℝ≥0∞) *
      ∫⁻ z : Fin 2 × SectorConfig n,
        Φ (tagJoin hN ((u, z.1), z.2)) *
          ENNReal.ofReal ((θ z.2) ^ 2) *
          ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((u, z.1), z.2))‖ ^ 2)
        ∂(Measure.count.prod (fermionConfigMeasure S n))
  have hJ_ae : J_cell =ᵐ[cellMeasure S] J_raw := by
    have hae := ae_columnMult_groundColumn_eNorm_sq E θ
    -- Rewrite via explicit norm helper
    filter_upwards [hae] with u hu
    dsimp [J_cell, J_raw]
    have hcongr :
        (∫⁻ p, Φ (tagJoin hN ((u, p.2.1), p.2.2)) *
            ‖columnMult S θ (E.column u) p‖ₑ ^ 2 ∂columnMeasure S n) =
        ∫⁻ p, ENNReal.ofReal (E.weight p.1) * (N : ℝ≥0∞) *
            (Φ (tagJoin hN ((u, p.2.1), p.2.2)) *
              ENNReal.ofReal ((θ p.2.2) ^ 2) *
              ENNReal.ofReal (‖E.cell.ψ p.1 (tagJoin hN ((u, p.2.1), p.2.2))‖ ^ 2))
          ∂columnMeasure S n := by
      refine lintegral_congr_ae ?_
      filter_upwards [hu] with p hp
      rw [hp]
      ring
    rw [hcongr]
    have hm_prod : Measurable fun p : ColumnIndex n =>
        ENNReal.ofReal (E.weight p.1) * (N : ℝ≥0∞) *
          (Φ (tagJoin hN ((u, p.2.1), p.2.2)) *
            ENNReal.ofReal ((θ p.2.2) ^ 2) *
            ENNReal.ofReal (‖E.cell.ψ p.1 (tagJoin hN ((u, p.2.1), p.2.2))‖ ^ 2)) := by
      refine measurable_from_prod_countable_right fun k => ?_
      dsimp only
      have htj : Measurable fun z : Fin 2 × SectorConfig n => tagJoin hN ((u, z.1), z.2) :=
        (tagJoin hN).measurable.comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      exact (measurable_const.mul measurable_const).mul
        (((hΦ_meas.comp htj).mul
          (ENNReal.measurable_ofReal.comp ((θ.continuous.measurable.comp measurable_snd).pow_const 2))).mul
          (ENNReal.measurable_ofReal.comp
            (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp htj).norm.pow_const 2)))
    rw [lintegral_prod _ hm_prod.aemeasurable, lintegral_count]
    refine tsum_congr fun k => ?_
    dsimp only
    have htj : Measurable fun z : Fin 2 × SectorConfig n => tagJoin hN ((u, z.1), z.2) :=
      (tagJoin hN).measurable.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hzk : Measurable fun z : Fin 2 × SectorConfig n =>
        Φ (tagJoin hN ((u, z.1), z.2)) *
          ENNReal.ofReal ((θ z.2) ^ 2) *
          ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((u, z.1), z.2))‖ ^ 2) :=
      ((hΦ_meas.comp htj).mul
        (ENNReal.measurable_ofReal.comp ((θ.continuous.measurable.comp measurable_snd).pow_const 2))).mul
        (ENNReal.measurable_ofReal.comp
          (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp htj).norm.pow_const 2))
    rw [lintegral_const_mul _ hzk]
  have hJ_raw_meas : Measurable J_raw := by
    refine Measurable.tsum fun k => ?_
    have htj : Measurable fun p : Cell × (Fin 2 × SectorConfig n) =>
        tagJoin hN ((p.1, p.2.1), p.2.2) :=
      (tagJoin hN).measurable.comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    have hm : Measurable fun p : Cell × (Fin 2 × SectorConfig n) =>
        Φ (tagJoin hN ((p.1, p.2.1), p.2.2)) *
          ENNReal.ofReal ((θ p.2.2) ^ 2) *
          ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((p.1, p.2.1), p.2.2))‖ ^ 2) :=
      ((hΦ_meas.comp htj).mul
        (ENNReal.measurable_ofReal.comp
          ((θ.continuous.measurable.comp (measurable_snd.comp measurable_snd)).pow_const 2))).mul
        (ENNReal.measurable_ofReal.comp
          (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp htj).norm.pow_const 2))
    exact hm.lintegral_prod_right'.const_mul (ENNReal.ofReal (E.weight k) * (N : ℝ≥0∞))
  -- Step 1: Transfer outer physical integral on `closedBall c r_tag` to `cellMeasure S`
  have hstep1 :
      (∫⁻ x in closedBall c r_tag, J_cell (cellPoint S x) ∂(volume : Measure Phys)) ≤
        ∫⁻ u, U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u * J_raw u ∂cellMeasure S := by
    have hJ_ae_phys :
        (fun x : Phys => J_cell (cellPoint S x)) =ᵐ[volume.restrict D]
          fun x : Phys => J_raw (cellPoint S x) := by
      have hqmp : QuasiMeasurePreserving (cellPoint S) (volume.restrict D) (cellMeasure S) := by
        -- On `D`, `chartPoint S c` and `cellPoint S` are inverse measurable maps
        refine ⟨(measurable_cellPoint S).aemeasurable,
          Measure.AbsolutelyContinuous.mk fun A hA hnull => ?_⟩
        rw [Measure.map_apply (measurable_cellPoint S) hA]
        have hchart : Measure.map (chartPoint S c) (cellMeasure S) (cellPoint S ⁻¹' A) =
            (volume.restrict D) (cellPoint S ⁻¹' A) := by
          rw [hmp.map_eq]
        rw [← hchart, Measure.map_apply hmp.measurable (hA.preimage (measurable_cellPoint S))]
        have hpre : chartPoint S c ⁻¹' (cellPoint S ⁻¹' A) = A := by
          ext u
          simp [cellPoint_chartPoint]
        rwa [hpre]
      exact hqmp.ae_eq_comp hJ_ae
    calc
      (∫⁻ x in closedBall c r_tag, J_cell (cellPoint S x) ∂volume)
        = ∫⁻ x in D, (closedBall c r_tag).indicator (fun x => J_cell (cellPoint S x)) x ∂volume := by
            rw [lintegral_indicator measurableSet_closedBall,
              Measure.restrict_restrict measurableSet_closedBall,
              inter_eq_self_of_subset_left hsubD]
      _ = ∫⁻ x in D, (closedBall c r_tag).indicator (fun x => J_raw (cellPoint S x)) x ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards [hJ_ae_phys] with x hx
            by_cases hmem : x ∈ closedBall c r_tag <;> simp [hmem, hx]
      _ ≤ ∫⁻ x in D, U_tag.indicator (fun _ => (1 : ℝ≥0∞)) (cellPoint S x) *
            J_raw (cellPoint S x) ∂volume := by
            refine lintegral_mono fun x => ?_
            by_cases hmem : x ∈ closedBall c r_tag
            · have hu : cellPoint S x ∈ U_tag :=
                mem_radialCoreBall_of_mem_closedBall S hmem
              simp [indicator_of_mem hmem, indicator_of_mem hu]
            · simp [indicator_of_notMem hmem]
      _ = ∫⁻ u, U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u * J_raw u ∂cellMeasure S := by
            have hg_meas : Measurable fun u : Cell =>
                U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u * J_raw u :=
              (measurable_const.indicator hU_tag_meas).mul hJ_raw_meas
            change (∫⁻ x in D,
              ((fun u => U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u * J_raw u) ∘ cellPoint S) x
                ∂volume) = _
            rw [← hmp.lintegral_comp (hg_meas.comp (measurable_cellPoint S))]
            refine lintegral_congr fun u => ?_
            dsimp only [Function.comp_apply]
            rw [cellPoint_chartPoint]
  -- Step 2: Reassemble `(u, (σ, q))` into `X = tagJoin hN ((u, σ), q)` and symmetrize over `i : Fin N`
  have hstep2 :
      (∫⁻ u, U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u * J_raw u ∂cellMeasure S) ≤
        ∫⁻ X, Φ X ∂E.configurationLaw := by
    have hind_meas : Measurable (U_tag.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hU_tag_meas
    have hmul_tsum : ∀ u : Cell,
        U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u * J_raw u =
          ∑' k : ℕ, ENNReal.ofReal (E.weight k) *
            ((N : ℝ≥0∞) *
              (U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u *
                ∫⁻ z : Fin 2 × SectorConfig n,
                  Φ (tagJoin hN ((u, z.1), z.2)) *
                    ENNReal.ofReal ((θ z.2) ^ 2) *
                    ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((u, z.1), z.2))‖ ^ 2)
                  ∂(Measure.count.prod (fermionConfigMeasure S n)))) := by
      intro u
      dsimp [J_raw]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      ring
    simp_rw [hmul_tsum]
    have hterm_meas : ∀ k : ℕ, Measurable fun u : Cell =>
        ENNReal.ofReal (E.weight k) *
          ((N : ℝ≥0∞) *
            (U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u *
              ∫⁻ z : Fin 2 × SectorConfig n,
                Φ (tagJoin hN ((u, z.1), z.2)) *
                  ENNReal.ofReal ((θ z.2) ^ 2) *
                  ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((u, z.1), z.2))‖ ^ 2)
                ∂(Measure.count.prod (fermionConfigMeasure S n)))) := by
      intro k
      have htj : Measurable fun p : Cell × (Fin 2 × SectorConfig n) =>
          tagJoin hN ((p.1, p.2.1), p.2.2) :=
        (tagJoin hN).measurable.comp
          ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))
      have hm : Measurable fun p : Cell × (Fin 2 × SectorConfig n) =>
          Φ (tagJoin hN ((p.1, p.2.1), p.2.2)) *
            ENNReal.ofReal ((θ p.2.2) ^ 2) *
            ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((p.1, p.2.1), p.2.2))‖ ^ 2) :=
        ((hΦ_meas.comp htj).mul
          (ENNReal.measurable_ofReal.comp
            ((θ.continuous.measurable.comp (measurable_snd.comp measurable_snd)).pow_const 2))).mul
          (ENNReal.measurable_ofReal.comp
            (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp htj).norm.pow_const 2))
      exact measurable_const.mul (measurable_const.mul (hind_meas.mul hm.lintegral_prod_right'))
    rw [lintegral_tsum fun k => (hterm_meas k).aemeasurable, E.lintegral_configurationLaw hΦ_meas]
    refine tsum_le_tsum fun k => ?_
    have htj_p : Measurable fun p : Cell × (Fin 2 × SectorConfig n) =>
        tagJoin hN ((p.1, p.2.1), p.2.2) :=
      (tagJoin hN).measurable.comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    have hm_k : Measurable fun u : Cell =>
        U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u *
          ∫⁻ z : Fin 2 × SectorConfig n,
            Φ (tagJoin hN ((u, z.1), z.2)) *
              ENNReal.ofReal ((θ z.2) ^ 2) *
              ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((u, z.1), z.2))‖ ^ 2)
            ∂(Measure.count.prod (fermionConfigMeasure S n)) := by
      have hm : Measurable fun p : Cell × (Fin 2 × SectorConfig n) =>
          Φ (tagJoin hN ((p.1, p.2.1), p.2.2)) *
            ENNReal.ofReal ((θ p.2.2) ^ 2) *
            ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((p.1, p.2.1), p.2.2))‖ ^ 2) :=
        ((hΦ_meas.comp htj_p).mul
          (ENNReal.measurable_ofReal.comp
            ((θ.continuous.measurable.comp (measurable_snd.comp measurable_snd)).pow_const 2))).mul
          (ENNReal.measurable_ofReal.comp
            (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp htj_p).norm.pow_const 2))
      exact hind_meas.mul hm.lintegral_prod_right'
    rw [lintegral_const_mul _ (hm_k.const_mul _), lintegral_const_mul _ hm_k]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    -- Pull `U_tag.indicator` inside the `(σ, q)` integral and reassemble via `lintegral_slices_tagJoin`
    let G₀ : (Fin N → Cell × Fin 2) → ℝ≥0∞ := fun X =>
      ENNReal.ofReal (U_tag.indicator (fun _ => (1 : ℝ)) (X (tagSlot hN)).1 *
        (θ (removeTagSlot hN X)) ^ 2) * Φ X
    have hG₀_meas : Measurable G₀ := by
      have h1 : Measurable fun X : Fin N → Cell × Fin 2 =>
          U_tag.indicator (fun _ => (1 : ℝ)) (X (tagSlot hN)).1 :=
        (measurable_const.indicator hU_tag_meas).comp
          (measurable_fst.comp (measurable_pi_apply (tagSlot hN)))
      have h2 : Measurable fun X : Fin N → Cell × Fin 2 => (θ (removeTagSlot hN X)) ^ 2 :=
        (θ.continuous.measurable.comp (measurable_removeTagSlot hN)).pow_const 2
      exact (ENNReal.measurable_ofReal.comp (h1.mul h2)).mul hΦ_meas
    have hslice_eq :
        (∫⁻ u, U_tag.indicator (fun _ => (1 : ℝ≥0∞)) u *
            (∫⁻ z : Fin 2 × SectorConfig n,
              Φ (tagJoin hN ((u, z.1), z.2)) *
                ENNReal.ofReal ((θ z.2) ^ 2) *
                ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((u, z.1), z.2))‖ ^ 2)
              ∂(Measure.count.prod (fermionConfigMeasure S n))) ∂cellMeasure S) =
          ∫⁻ X, ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ X ∂fermionConfigMeasure S N := by
      have hprod_meas : Measurable fun X : Fin N → Cell × Fin 2 =>
          ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ X :=
        (ENNReal.measurable_ofReal.comp
          ((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.norm.pow_const 2)).mul hG₀_meas
      rw [← lintegral_slices_tagJoin (S := S) hN hprod_meas]
      refine lintegral_congr fun u => ?_
      have htj_u : Measurable fun z : Fin 2 × SectorConfig n => tagJoin hN ((u, z.1), z.2) :=
        (tagJoin hN).measurable.comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hz_meas : Measurable fun z : Fin 2 × SectorConfig n =>
          Φ (tagJoin hN ((u, z.1), z.2)) *
            ENNReal.ofReal ((θ z.2) ^ 2) *
            ENNReal.ofReal (‖E.cell.ψ k (tagJoin hN ((u, z.1), z.2))‖ ^ 2) :=
        ((hΦ_meas.comp htj_u).mul
          (ENNReal.measurable_ofReal.comp ((θ.continuous.measurable.comp measurable_snd).pow_const 2))).mul
          (ENNReal.measurable_ofReal.comp
            (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp htj_u).norm.pow_const 2))
      rw [← lintegral_const_mul _ hz_meas]
      refine lintegral_congr fun z => ?_
      dsimp only [G₀]
      rw [tagJoin_tagSlot, removeTagSlot_tagJoin]
      by_cases hu_mem : u ∈ U_tag
      · simp only [indicator_of_mem hu_mem, one_mul]
        ring
      · simp [indicator_of_notMem hu_mem]
    rw [hslice_eq]
    -- Symmetrize over all `N` slots via `Equiv.swap (tagSlot hN) i`
    let σ_slot : Fin N → Equiv.Perm (Fin N) := fun i => Equiv.swap (tagSlot hN) i
    have hN_sum :
        (N : ℝ≥0∞) *
            (∫⁻ X, ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ X ∂fermionConfigMeasure S N) =
          ∑ i : Fin N,
            ∫⁻ X, ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ (X ∘ σ_slot i)
              ∂fermionConfigMeasure S N := by
      have heach : ∀ i : Fin N,
          (∫⁻ X, ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ (X ∘ σ_slot i)
            ∂fermionConfigMeasure S N) =
          ∫⁻ X, ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ X ∂fermionConfigMeasure S N :=
        fun i => lintegral_perm_of_fermion (E.member_fermion k) (σ_slot i) hG₀_meas
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hN_sum]
    have hperm_meas : ∀ i : Fin N, Measurable fun X : Fin N → Cell × Fin 2 =>
        ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ (X ∘ σ_slot i) := by
      intro i
      have hcomp : Measurable fun X : Fin N → Cell × Fin 2 => X ∘ σ_slot i :=
        Measurable.of_eval fun j => measurable_pi_apply (σ_slot i j)
      exact (ENNReal.measurable_ofReal.comp
        ((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.norm.pow_const 2)).mul
        (hG₀_meas.comp hcomp)
    rw [← lintegral_finsetSum _ fun i _ => hperm_meas i]
    refine lintegral_mono fun X => ?_
    -- Pointwise combinatorial unique-tag inequality on `X`!
    let w_X : Fin N → ℝ := fun i => θ (removeTagSlot hN (X ∘ σ_slot i))
    have hw_mem : ∀ i : Fin N, 0 ≤ w_X i ∧ w_X i ≤ 1 := fun i => hθ_mem _
    have hw_zero : ∀ i : Fin N, (∃ j : Fin N, j ≠ i ∧ (X j).1 ∈ U_hole) → w_X i = 0 := by
      rintro i ⟨j, hji, hj_mem⟩
      dsimp [w_X]
      apply hθ_zero
      let k_slot : Fin N := σ_slot i j
      have hk_ne : k_slot ≠ tagSlot hN := by
        intro heq
        have h1 : σ_slot i k_slot = σ_slot i (tagSlot hN) := congrArg (σ_slot i) heq
        simp only [k_slot, σ_slot, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
        exact hji h1
      obtain ⟨m, hm⟩ := exists_spectator_of_ne_tagSlot hN (X ∘ σ_slot i) hk_ne
      refine taggedCount_ne_zero_of_mem (m := m) ?_
      rw [hm]
      dsimp [Function.comp_apply, k_slot, σ_slot]
      rw [Equiv.swap_apply_self]
      exact hj_mem
    have hcomb := unique_tag_indicator_sum_le_one (fun i : Fin N => (X i).1) hU_sub w_X hw_mem hw_zero
    have hsum_X :
        (∑ i : Fin N, ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ (X ∘ σ_slot i)) =
          ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) *
            ENNReal.ofReal
              (∑ i : Fin N, U_tag.indicator (fun _ => (1 : ℝ)) (X i).1 * (w_X i) ^ 2) *
            Φ X := by
      have hterm : ∀ i : Fin N,
          ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * G₀ (X ∘ σ_slot i) =
            ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) *
              (ENNReal.ofReal (U_tag.indicator (fun _ => (1 : ℝ)) (X i).1 * (w_X i) ^ 2) * Φ X) := by
        intro i
        dsimp only [G₀, w_X, σ_slot, Function.comp_apply]
        rw [Equiv.swap_apply_left, hΦ_symm (Equiv.swap (tagSlot hN) i) X]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _), mul_assoc]
    rw [hsum_X]
    calc
      ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) *
          ENNReal.ofReal
            (∑ i : Fin N, U_tag.indicator (fun _ => (1 : ℝ)) (X i).1 * (w_X i) ^ 2) *
          Φ X
        ≤ ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * ENNReal.ofReal 1 * Φ X :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hcomb) zero_le)
              zero_le
      _ = ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * Φ X := by
            rw [ENNReal.ofReal_one, mul_one]
  exact hstep1.trans hstep2

private theorem taggedCount_le_tagJoin {N n : ℕ} (hN : N = n + 1) (U : Set Cell)
    (u : Cell × Fin 2) (q : Fin n → Cell × Fin 2) :
    taggedCount U q ≤ taggedCount U (tagJoin hN (u, q)) := by
  classical
  unfold taggedCount regionTagCount
  have hcard :
      (Finset.univ.filter fun m : Fin n => (q m).1 ∈ U).card ≤
        (Finset.univ.filter fun i : Fin N => (tagJoin hN (u, q) i).1 ∈ U).card := by
    refine Finset.card_le_card_of_injOn (fun m : Fin n => Fin.cast hN.symm m.succ) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [tagJoin_apply, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.cons_succ]
      exact hm
    · intro m₁ _ m₂ _ heq
      exact Fin.succ_injective _ ((Fin.cast_injective hN.symm) heq)
  exact_mod_cast hcard

private theorem taggedCount_perm {N : ℕ} (U : Set Cell) (σ : Equiv.Perm (Fin N))
    (X : Fin N → Cell × Fin 2) :
    taggedCount U (X ∘ σ) = taggedCount U X := by
  classical
  unfold taggedCount regionTagCount
  congr 1
  exact Finset.card_bij (fun i _ => σ i)
    (fun i hi => by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi)
    (fun _ _ _ _ h => σ.injective h)
    (fun j hj => ⟨σ.symm j,
      by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply] using hj,
      σ.apply_symm_apply j⟩)

/-- **Outer-tube `α = 0` translated count moment base (base case, `∀ r_win p y₀`):**
from `ground_window_count_moment (groundCountExpMoment_physical M)` and
`unique_tag_column_lintegral_le_configurationLaw`, for every window radius `r_win : ℝ` and power
`p : ℕ` there is `C_cnt ≥ 0` bounding the outer-tube `p`-th translated spectator count moment
uniformly across all `(l, hl, E, c, y₀)` and admissible outer gates `θ`. -/
theorem outerTube_base_count_moment_bound {Λ : Lattice} (M : NeutralMotif Λ)
    (r_win : ℝ) (p : ℕ) :
    ∃ C_cnt : ℝ, 0 ≤ C_cnt ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c y₀ : Phys)
        {r_tag r_hole ρ : ℝ},
        r_tag ≤ r_hole → r_hole ≤ ρ →
        ChartFits (Λ.supercell l hl) ρ →
        ∀ (θ : Rep (spectators M l)),
          (∀ q, 0 ≤ θ q ∧ θ q ≤ 1) →
          (∀ q, taggedCount (radialCoreBall (Λ.supercell l hl) c r_hole) q ≠ 0 → θ q = 0) →
          (∫⁻ x in closedBall c r_tag,
              (∫⁻ w, ENNReal.ofReal
                  (((1 + taggedCount (radialCoreBall (Λ.supercell l hl) y₀ r_win) w.2.2) ^ p) *
                    ‖columnMult (Λ.supercell l hl) θ
                      (E.column (cellPoint (Λ.supercell l hl) x)) w‖ ^ 2)
                ∂columnMeasure (Λ.supercell l hl) (spectators M l))
            ∂(volume : Measure Phys)) ≤ ENNReal.ofReal C_cnt := by
  obtain ⟨C_cnt, hC0, hmom⟩ :=
    ground_window_count_moment (groundCountExpMoment_physical M) r_win p
  refine ⟨C_cnt, hC0, fun l hl E c y₀ {r_tag r_hole ρ} hr_le hr_fit hFit θ hθ_mem hθ_zero => ?_⟩
  let S := Λ.supercell l hl
  let n := spectators M l
  let N := M.q * l ^ 3
  let hN := particles_succ M hl
  let W := radialCoreBall S y₀ r_win
  let Φ : (Fin N → Cell × Fin 2) → ℝ≥0∞ :=
    fun X => ENNReal.ofReal ((1 + taggedCount W X) ^ p)
  have hΦ_meas : Measurable Φ :=
    ENNReal.measurable_ofReal.comp
      (((measurable_taggedCount (N := N) (measurableSet_radialCoreBall S y₀ r_win)).const_add 1
        ).pow_const p)
  have hΦ_symm : ∀ (σ : Equiv.Perm (Fin N)) X, Φ (X ∘ σ) = Φ X := fun σ X => by
    dsimp [Φ]
    rw [taggedCount_perm]
  -- Monotonicity from spectator count to full `N`-electron count + unique-tag transfer
  have hmono_lhs :
      (∫⁻ x in closedBall c r_tag,
          (∫⁻ w, ENNReal.ofReal
              (((1 + taggedCount W w.2.2) ^ p) *
                ‖columnMult S θ (E.column (cellPoint S x)) w‖ ^ 2)
            ∂columnMeasure S n)
        ∂volume) ≤
        ∫⁻ x in closedBall c r_tag,
          (∫⁻ w, Φ (tagJoin hN ((cellPoint S x, w.2.1), w.2.2)) *
              ‖columnMult S θ (E.column (cellPoint S x)) w‖ₑ ^ 2
            ∂columnMeasure S n)
        ∂volume := by
    refine lintegral_mono fun x => lintegral_mono fun w => ?_
    have hcnt_nn : 0 ≤ taggedCount W w.2.2 := (taggedCount_le W w.2.2).1
    have hpow_le :
        (1 + taggedCount W w.2.2) ^ p ≤
          (1 + taggedCount W (tagJoin hN ((cellPoint S x, w.2.1), w.2.2))) ^ p :=
      pow_le_pow_left₀ (by linarith)
        (add_le_add_right (taggedCount_le_tagJoin hN W (cellPoint S x, w.2.1) w.2.2) 1) p
    rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) p),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow_le) zero_le
  -- Bound `∫⁻ X, Φ X ∂E.configurationLaw` by `ENNReal.ofReal C_cnt` via finite truncations `J`
  have hcfg_le : (∫⁻ X, Φ X ∂E.configurationLaw) ≤ ENNReal.ofReal C_cnt := by
    rw [E.lintegral_configurationLaw hΦ_meas]
    refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
    have heach : ∀ k : ℕ,
        ENNReal.ofReal (E.weight k) *
            (∫⁻ X, ENNReal.ofReal (‖E.cell.ψ k X‖ ^ 2) * Φ X ∂fermionConfigMeasure S N) =
          ENNReal.ofReal
            (E.weight k * ∫ X, (1 + taggedCount W X) ^ p * ‖E.cell.ψ k X‖ ^ 2
              ∂fermionConfigMeasure S N) := by
      intro k
      have hint_k := count_moment_integrable S (measurableSet_radialCoreBall S y₀ r_win) p
        (E.cell.ψ k)
      have hof := ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun X =>
        mul_nonneg (pow_nonneg (by linarith [(taggedCount_le W X).1]) p) (sq_nonneg _))
      rw [ENNReal.ofReal_mul (E.weight_nonneg k), hof]
      congr 1
      refine lintegral_congr fun X => ?_
      dsimp [Φ]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    rw [Finset.sum_congr rfl fun k _ => heach k]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (E.weight_nonneg k) (integral_nonneg fun X =>
        mul_nonneg (pow_nonneg (by linarith [(taggedCount_le W X).1]) p) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hmom E y₀ J)
  exact hmono_lhs.trans
    ((unique_tag_column_lintegral_le_configurationLaw E hr_le hr_fit hFit c θ hθ_mem hθ_zero
      hΦ_meas hΦ_symm).trans hcfg_le)

/-! ## 3. Off-pole tagged potential representative & harmonic smearing invariance -/

private theorem cellPoint_sub_eq (S : Lattice) (x y : Phys) :
    cellPoint S (x - y) = cellPoint S x - cellPoint S y := by
  have h := cellPoint_add S (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-! ### Differentiation under the compact `η`-smear integral and Cauchy--Schwarz on `closedBall 0 a` -/

private theorem physPartial_smear_shift {r_η : ℝ} {K : Phys → ℝ}
    (hK_smooth : ContDiff ℝ ∞ K) (hK_supp : Function.support K ⊆ ball 0 r_η)
    {Φ : Phys → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (j : Fin 3) (v : Phys) :
    physPartial j (fun y : Phys => ∫ u : Phys, K u * Φ (u + y)) v =
      ∫ u : Phys, K u * physPartial j Φ (u + v) := by
  by_cases hr : r_η ≤ 0
  · have hK0 : ∀ u : Phys, K u = 0 := fun u =>
      Function.notMem_support.mp fun hm => by
        rw [ball_eq_empty.mpr hr] at hK_supp
        exact hK_supp hm
    have hfun : (fun y : Phys => ∫ u : Phys, K u * Φ (u + y)) = fun _ => 0 := by
      funext y
      simp [hK0]
    rw [hfun]
    unfold physPartial
    simp [hK0, fderiv_const_apply]
  push Not at hr
  let S_K := closedBall (0 : Phys) r_η
  have hrestr : ∀ (g : Phys → ℝ),
      (∫ u : Phys, K u * g u) = ∫ u in S_K, K u * g u := by
    intro g
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ S_K
    · rw [indicator_of_mem hu]
    · have h0 : K u = 0 := Function.notMem_support.mp fun hm =>
        hu (ball_subset_closedBall (hK_supp hm))
      rw [indicator_of_notMem hu]
      dsimp only
      rw [h0, zero_mul]
  have hfun_eq : (fun y : Phys => ∫ u : Phys, K u * Φ (u + y)) =
      fun y : Phys => ∫ u in S_K, K u * Φ (u + y) :=
    funext fun y => hrestr (fun u => Φ (u + y))
  rw [hfun_eq, hrestr (fun u => physPartial j Φ (u + v))]
  -- Dominated differentiation on compact `S_K` over `y ∈ ball v 1`
  let F : Phys → Phys → ℝ := fun y u => K u * Φ (u + y)
  let F' : Phys → Phys → (Phys →L[ℝ] ℝ) :=
    fun y u => K u • fderiv ℝ Φ (u + y)
  have hcont_norm : Continuous fun p : Phys × Phys => ‖F' p.1 p.2‖ := by
    have hc : Continuous fun p : Phys × Phys => F' p.1 p.2 :=
      (hK_smooth.continuous.comp continuous_snd).smul
        ((hΦ.continuous_fderiv (by simp)).comp (continuous_snd.add continuous_fst))
    exact hc.norm
  obtain ⟨B, hB⟩ := ((isCompact_closedBall v 1).prod (isCompact_closedBall (0 : Phys) r_η)
    ).exists_bound_of_continuousOn hcont_norm.continuousOn
  have hhas : HasFDerivAt (fun y : Phys => ∫ u in S_K, F y u)
      (∫ u in S_K, F' v u) v := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := F') (bound := fun _ => B)
      (μ := volume.restrict S_K) (Metric.ball_mem_nhds v zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun y =>
        ((hK_smooth.continuous.mul (hΦ.continuous.comp
          (continuous_id.add continuous_const))).aestronglyMeasurable)
    · exact ((hK_smooth.continuous.mul (hΦ.continuous.comp
        (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r_η))
    · exact ((hK_smooth.continuous.smul
        ((hΦ.continuous_fderiv (by simp)).comp (continuous_id.add continuous_const))
        ).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with u hu y hy
      have hmem : (y, u) ∈ closedBall v 1 ×ˢ S_K := ⟨ball_subset_closedBall hy, hu⟩
      simpa only [norm_norm] using hB (y, u) hmem
    · exact integrableOn_const (isCompact_closedBall (0 : Phys) r_η).measure_lt_top.ne
    · filter_upwards with u y _
      have h1 : HasFDerivAt (fun y' : Phys => Φ (u + y')) (fderiv ℝ Φ (u + y)) y :=
        ((hΦ.differentiable (by simp) (u + y)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_add u)).congr_fderiv (ContinuousLinearMap.comp_id _)
      exact h1.const_smul (K u)
  unfold physPartial
  rw [hhas.fderiv]
  have hint_F' : IntegrableOn (F' v) S_K volume :=
    ((hK_smooth.continuous.smul
      ((hΦ.continuous_fderiv (by simp)).comp (continuous_id.add continuous_const))
      ).continuousOn.integrableOn_compact (isCompact_closedBall 0 r_η))
  have happly := (ContinuousLinearMap.apply ℝ ℝ (physBasisVec j)).integral_comp_comm hint_F'
  simpa [F', smul_apply, smul_eq_mul] using happly.symm

/-! ## 4. Uniform single-charge self-field bound & `α = 0` field base bounds -/

/-- **Uniform `l`-independent `L²` bound on a single-electron smeared self-field:**
under smearing smallness (`GreenSmear r_η η.profile`, `0 < δ`, lattice separation `8 * δ`,
`2 * r_η ≤ δ`), for every ball radius `R : ℝ` there exists `C_self ≥ 0` independent of
`(l, hl, G, z₀, p, v₀)` bounding
`WardShell.fieldEnergy (closedBall v₀ R) (smearChart (Λ.supercell l hl) G η [(-1, z₀)] p) ≤ C_self`. -/
theorem uniform_singleCharge_fieldEnergy_le {Λ : Lattice} (η : NeutralSmear)
    {δ r_η : ℝ} (hη : GreenSmear r_η η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (R : ℝ) :
    ∃ C_self : ℝ, 0 ≤ C_self ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
        IsPeriodicGreen (Λ.supercell l hl) G →
        ∀ (z₀ : Cell) (p : Fin 3 → ℝ) (v₀ : Phys),
          WardShell.fieldEnergy (closedBall v₀ R)
            (smearChart (Λ.supercell l hl) G η [((-1 : ℝ), z₀)] p) ≤ C_self := by
  obtain ⟨b, hb0, hdata⟩ := short_kernel_uniform_data Λ η hη hδ hsep hrδ
    (show 4 * r_η < 4 * r_η + 1 by linarith) newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)
  obtain ⟨D_prim, hD_prim_nn, hD_prim_bd⟩ :=
    WardShell.primitive_chart_radius Λ (by norm_num : (0 : ℝ) ≤ 1)
  let r₀ : ℝ := (17 * (D_prim + 1))⁻¹
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    positivity
  obtain ⟨V₀, hV₀⟩ := exists_finset_ball_cover (max R 0) hr₀_pos
  refine ⟨(V₀.card : ℝ) * (4 * Real.pi * b), by positivity,
    fun l hl {G} hG z₀ p v₀ => ?_⟩
  rcases lt_or_ge R 0 with hR_neg | hR_nn
  · unfold WardShell.fieldEnergy
    rw [closedBall_eq_empty.mpr hR_neg, Measure.restrict_empty, integral_zero_measure]
    positivity
  let S := Λ.supercell l hl
  -- Total Dirichlet energy of `[(-1, z₀)]` over the supercell torus `S` is `4π * K(0) ≤ 4π * b`
  have htot_cell :
      (∫ θ, ‖neutralField S G η [((-1 : ℝ), z₀)] θ‖ ^ 2 ∂cellMeasure S) ≤
        4 * Real.pi * b := by
    rw [dirichletFieldEnergy_list S hG η [((-1 : ℝ), z₀)],
      smear_pairing_list S hG η [((-1 : ℝ), z₀)] [((-1 : ℝ), z₀)]]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sub_self, add_zero]
    have hsym : smearPair S G η 0 = symmetricSmearPair S G η 0 := by
      simp [symmetricSmearPair]
    have hmul1 : (-1 : ℝ) * -1 * smearPair S G η 0 = symmetricSmearPair S G η 0 := by
      rw [hsym]; ring
    rw [hmul1]
    exact mul_le_mul_of_nonneg_left (hdata l hl G hG).1 (by positivity)
  -- Each small ball `closedBall (v₀ + w) r₀` fits in a single fundamental chart of `S` for ALL `l ≥ 1`
  have hFit_r0 : ChartFits S r₀ := by
    intro v hv d
    let u : Phys := r₀⁻¹ • v
    have hu_norm : ‖u‖ ≤ 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le)]
      exact (inv_mul_le_iff₀ hr₀_pos).mpr (by linarith)
    have hu_axis : ∀ j : Fin 3, |u j| ≤ 1 := fun j =>
      (show |u j| ≤ ‖u‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j).trans
        hu_norm
    have hcoord_u : ∀ d' : Fin 3, |toCoord Λ u d'| ≤ D_prim := hD_prim_bd u hu_axis
    have hcoord_v : ∀ d' : Fin 3, |toCoord Λ v d'| ≤ r₀ * D_prim := fun d' => by
      have hv_eq : v = r₀ • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
      have hlin_fn : toCoord Λ (r₀ • u) = r₀ • toCoord Λ u := by
        unfold toCoord
        exact Matrix.mulVec_smul _ _ _
      have hlin_coord : toCoord Λ v d' = r₀ * toCoord Λ u d' := by
        rw [hv_eq, congrFun hlin_fn d', Pi.smul_apply, smul_eq_mul]
      rw [hlin_coord, abs_mul, abs_of_pos hr₀_pos]
      exact mul_le_mul_of_nonneg_left (hcoord_u d') hr₀_pos.le
    have hsize : 16 * (r₀ * D_prim) < (l : ℝ) := by
      have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hlt1 : 16 * (r₀ * D_prim) < 1 := by
        dsimp [r₀]
        rw [show 16 * ((17 * (D_prim + 1))⁻¹ * D_prim) =
            (16 * D_prim) / (17 * (D_prim + 1)) by ring]
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have h16 := WardShell.fits_supercell Λ hl v (r₀ * D_prim) hcoord_v hsize d
    linarith
  let f_chart : Phys → ℝ := fun v =>
    ‖gradient (smearChart S G η [((-1 : ℝ), z₀)] p) v‖ ^ 2
  have hf_eq : ∀ v : Phys,
      f_chart v = ‖neutralField S G η [((-1 : ℝ), z₀)] (toCell (p + toCoord S v))‖ ^ 2 := by
    intro v
    dsimp [f_chart]
    change ‖gradient (fun r => smearedPotential S G η [((-1 : ℝ), z₀)]
      (toCell (p + toCoord S r))) v‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η [((-1 : ℝ), z₀)] p v, norm_neg]
  have hf_cont : Continuous f_chart := by
    rw [funext hf_eq]
    have hred : Continuous (toCoord S) :=
      (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    have hγ : Continuous fun v : Phys => toCell (p + toCoord S v) :=
      (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
        (continuous_const.add hred)
    exact ((neutralField_continuous S hG η _).comp hγ).norm.pow 2
  have hsmall_ball : ∀ w : Phys,
      (∫ v in closedBall (v₀ + w) r₀, f_chart v) ≤ 4 * Real.pi * b := by
    intro w
    let p_phys : Phys := fromCoord S p
    let c' : Phys := p_phys + (v₀ + w)
    let D' := hardyChartRegion S (centredChart S c')
    have hD' : MeasurableSet D' := measurableSet_chartRegion S c'
    have hmp' : MeasurePreserving (chartPoint S c') (cellMeasure S) (volume.restrict D') :=
      measurePreserving_hardyChartPosition S (centredChart S c')
    have hsub' : closedBall c' r₀ ⊆ D' :=
      (closedBall_subset_closedBall (by linarith : r₀ ≤ 2 * r₀)).trans
        (closedBall_subset_chartRegion hFit_r0 c')
    -- Shift `v ↦ p_phys + v` maps `closedBall (v₀ + w) r₀` to `closedBall c' r₀`
    have hcell_shift : ∀ v : Phys,
        toCell (p + toCoord S v) = cellPoint S (p_phys + v) := by
      intro v
      have hadd : toCoord S (p_phys + v) = p + toCoord S v := by
        change S.A⁻¹.mulVec ((fun i => p_phys i) + (fun i => v i)) = _
        rw [Matrix.mulVec_add]
        have hp0 : toCoord S p_phys = p := toCoord_fromCoord S p
        exact congrArg (· + toCoord S v) hp0
      change toCell (p + toCoord S v) = toCell (toCoord S (p_phys + v))
      rw [hadd]
    have htrans_eq :
        (∫ v in closedBall (v₀ + w) r₀, f_chart v) =
          ∫ x in closedBall c' r₀,
            ‖neutralField S G η [((-1 : ℝ), z₀)] (cellPoint S x)‖ ^ 2 := by
      simp_rw [hf_eq, hcell_shift]
      rw [← integral_indicator measurableSet_closedBall,
        ← integral_indicator measurableSet_closedBall]
      rw [← integral_add_right_eq_self
        (fun x : Phys =>
          (closedBall c' r₀).indicator
            (fun y => ‖neutralField S G η [((-1 : ℝ), z₀)] (cellPoint S y)‖ ^ 2) x)
        p_phys]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hmem_iff : v ∈ closedBall (v₀ + w) r₀ ↔ v + p_phys ∈ closedBall c' r₀ := by
        simp only [mem_closedBall, dist_eq_norm, c']
        have heq : v + p_phys - (p_phys + (v₀ + w)) = v - (v₀ + w) := by abel
        rw [heq]
      dsimp only
      by_cases hv_mem : v ∈ closedBall (v₀ + w) r₀
      · rw [indicator_of_mem hv_mem, indicator_of_mem (hmem_iff.mp hv_mem), add_comm p_phys v]
      · rw [indicator_of_notMem hv_mem,
          indicator_of_notMem (fun h => hv_mem (hmem_iff.mpr h))]
    rw [htrans_eq]
    have hF_cell_cont : Continuous fun x : Phys =>
        ‖neutralField S G η [((-1 : ℝ), z₀)] (cellPoint S x)‖ ^ 2 :=
      (((neutralField_continuous S hG η _).comp (continuous_cellPoint S)).norm).pow 2
    have hD'_int : IntegrableOn
        (fun x : Phys => ‖neutralField S G η [((-1 : ℝ), z₀)] (cellPoint S x)‖ ^ 2) D' volume := by
      obtain ⟨M_nf, hM_nf⟩ := isCompact_univ.exists_bound_of_continuousOn
        ((neutralField_continuous S hG η [((-1 : ℝ), z₀)]).norm.pow 2).continuousOn
      have hD'_fin : volume D' < (⊤ : ℝ≥0∞) := by
        have hvol_D : (volume.restrict D') D' = volume D' := by
          rw [Measure.restrict_apply_self]
        rw [← hvol_D, ← hmp'.map_eq, Measure.map_apply hmp'.measurable hD']
        refine lt_of_le_of_lt (measure_mono (subset_univ _)) ?_
        unfold cellMeasure
        have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
        simp [ENNReal.ofReal_lt_top]
      exact (integrableOn_const hD'_fin.ne).mono' hF_cell_cont.aestronglyMeasurable
        (Eventually.of_forall fun x => hM_nf (cellPoint S x) (mem_univ _))
    have hle_D' :
        (∫ x in closedBall c' r₀,
          ‖neutralField S G η [((-1 : ℝ), z₀)] (cellPoint S x)‖ ^ 2) ≤
        ∫ x in D',
          ‖neutralField S G η [((-1 : ℝ), z₀)] (cellPoint S x)‖ ^ 2 :=
      setIntegral_mono_set hD'_int (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ hx => hsub' hx)
    have hD'_eq_cell :
        (∫ x in D', ‖neutralField S G η [((-1 : ℝ), z₀)] (cellPoint S x)‖ ^ 2) =
          ∫ θ, ‖neutralField S G η [((-1 : ℝ), z₀)] θ‖ ^ 2 ∂cellMeasure S := by
      conv_lhs => rw [← hmp'.map_eq]
      rw [integral_map hmp'.measurable.aemeasurable
        (by rw [hmp'.map_eq]; exact hD'_int.aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      dsimp only
      rw [cellPoint_chartPoint]
    exact (hle_D'.trans_eq hD'_eq_cell).trans htot_cell
  -- Cover `closedBall v₀ R` by `w ∈ V₀`
  have hcover_v0 : closedBall v₀ R ⊆ ⋃ w ∈ V₀, closedBall (v₀ + w) r₀ := by
    intro v hv
    have hv0 : v - v₀ ∈ closedBall (0 : Phys) (max R 0) := by
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖v - v₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hv
      exact h1.trans (le_max_left R 0)
    obtain ⟨w, hwV, hw_ball⟩ := mem_iUnion₂.mp (hV₀ hv0)
    refine mem_iUnion₂.mpr ⟨w, hwV, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hw_ball ⊢
    have heq : v - (v₀ + w) = (v - v₀) - w := by abel
    rwa [heq]
  have hof_le :
      ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ R)
          (smearChart S G η [((-1 : ℝ), z₀)] p)) ≤
        ENNReal.ofReal ((V₀.card : ℝ) * (4 * Real.pi * b)) := by
    have hof_eq : ∀ (O : Set Phys), IsCompact O →
        ENNReal.ofReal (∫ v in O, f_chart v) =
          ∫⁻ v in O, ENNReal.ofReal (f_chart v) := fun O hO =>
      ofReal_integral_eq_lintegral_ofReal (hf_cont.continuousOn.integrableOn_compact hO)
        (ae_of_all _ fun _ => sq_nonneg _)
    change ENNReal.ofReal (∫ v in closedBall v₀ R, f_chart v) ≤ _
    rw [hof_eq _ (isCompact_closedBall v₀ R)]
    have hg_meas : Measurable fun v : Phys => ENNReal.ofReal (f_chart v) :=
      ENNReal.measurable_ofReal.comp hf_cont.measurable
    have hunion_le :
        (∫⁻ v in closedBall v₀ R, ENNReal.ofReal (f_chart v)) ≤
          ∑ w ∈ V₀, ∫⁻ v in closedBall (v₀ + w) r₀, ENNReal.ofReal (f_chart v) := by
      rw [← lintegral_indicator measurableSet_closedBall]
      have hsum_ind :
          (∑ w ∈ V₀, ∫⁻ v in closedBall (v₀ + w) r₀, ENNReal.ofReal (f_chart v)) =
            ∫⁻ v, ∑ w ∈ V₀, (closedBall (v₀ + w) r₀).indicator
              (fun y => ENNReal.ofReal (f_chart y)) v := by
        rw [lintegral_finsetSum V₀ fun w _ => hg_meas.indicator measurableSet_closedBall]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [lintegral_indicator measurableSet_closedBall]
      rw [hsum_ind]
      refine lintegral_mono fun v => ?_
      by_cases hv : v ∈ closedBall v₀ R
      · obtain ⟨w₀, hw₀, hvw₀⟩ := mem_iUnion₂.mp (hcover_v0 hv)
        rw [indicator_of_mem hv]
        calc
          ENNReal.ofReal (f_chart v)
            = (closedBall (v₀ + w₀) r₀).indicator
                (fun y => ENNReal.ofReal (f_chart y)) v :=
              (indicator_of_mem hvw₀ (fun y => ENNReal.ofReal (f_chart y))).symm
          _ ≤ ∑ w ∈ V₀, (closedBall (v₀ + w) r₀).indicator
                (fun y => ENNReal.ofReal (f_chart y)) v :=
              Finset.single_le_sum
                (f := fun w => (closedBall (v₀ + w) r₀).indicator
                  (fun y => ENNReal.ofReal (f_chart y)) v)
                (fun _ _ => zero_le) hw₀
      · rw [indicator_of_notMem hv]
        exact zero_le
    calc
      (∫⁻ v in closedBall v₀ R, ENNReal.ofReal (f_chart v))
        ≤ ∑ w ∈ V₀, ∫⁻ v in closedBall (v₀ + w) r₀, ENNReal.ofReal (f_chart v) := hunion_le
      _ ≤ ∑ _w ∈ V₀, ENNReal.ofReal (4 * Real.pi * b) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [← hof_eq _ (isCompact_closedBall (v₀ + w) r₀)]
            exact ENNReal.ofReal_le_ofReal (hsmall_ball w)
      _ = ENNReal.ofReal ((V₀.card : ℝ) * (4 * Real.pi * b)) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof_le

/-- **Bounded self-field relocation inequality:** moving the tag slot in `chargeList`
from `z_mov : Cell` to the frozen centre `z_frozen : Cell` changes the restored patch `fieldEnergy`
by at most `3` times the moving-tag `fieldEnergy` plus `3` times each single-electron self-field
energy. -/
theorem frozenRestoredFieldEnergy_le_moving_and_self {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (p : Fin 3 → ℝ) {O : Set Phys} (hO : IsCompact O)
    (z_frozen z_mov : Cell) (σ_f σ_m : Fin 2)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    let S := Λ.supercell l hl
    let hN := particles_succ M hl
    WardShell.fieldEnergy O
        (smearChart S G η (chargeList M hl (tagJoin hN ((z_frozen, σ_f), q))) p) ≤
      3 * WardShell.fieldEnergy O
          (smearChart S G η (chargeList M hl (tagJoin hN ((z_mov, σ_m), q))) p) +
        3 * WardShell.fieldEnergy O (smearChart S G η [((-1 : ℝ), z_frozen)] p) +
        3 * WardShell.fieldEnergy O (smearChart S G η [((-1 : ℝ), z_mov)] p) := by
  let S := Λ.supercell l hl
  let hN := particles_succ M hl
  let γ : Phys → Cell := fun v => toCell (p + toCoord S v)
  have hγ : Continuous γ := by
    have hred : Continuous (toCoord S) :=
      (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add hred)
  let X_fr := chargeList M hl (tagJoin hN ((z_frozen, σ_f), q))
  let X_mv := chargeList M hl (tagJoin hN ((z_mov, σ_m), q))
  let X_sf := [((-1 : ℝ), z_frozen)]
  let X_sm := [((-1 : ℝ), z_mov)]
  have hgrad_eq : ∀ (L : List (ℝ × Cell)) (v : Phys),
      ‖gradient (smearChart S G η L p) v‖ ^ 2 = ‖neutralField S G η L (γ v)‖ ^ 2 := by
    intro L v
    change ‖gradient (fun r => smearedPotential S G η L (toCell (p + toCoord S r))) v‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η L p v, norm_neg]
  have hcont_L : ∀ (L : List (ℝ × Cell)),
      Continuous (fun v : Phys => ‖gradient (smearChart S G η L p) v‖ ^ 2) := fun L => by
    rw [funext (hgrad_eq L)]
    exact ((neutralField_continuous S hG η L).comp hγ).norm.pow 2
  have hpt : ∀ v : Phys,
      ‖gradient (smearChart S G η X_fr p) v‖ ^ 2 ≤
        3 * ‖gradient (smearChart S G η X_mv p) v‖ ^ 2 +
          3 * ‖gradient (smearChart S G η X_sf p) v‖ ^ 2 +
          3 * ‖gradient (smearChart S G η X_sm p) v‖ ^ 2 := by
    intro v
    rw [hgrad_eq X_fr v, hgrad_eq X_mv v, hgrad_eq X_sf v, hgrad_eq X_sm v]
    have h1 := neutralField_chargeList_tagJoin M η hl hG z_frozen σ_f q (γ v)
    have h2 := neutralField_chargeList_tagJoin M η hl hG z_mov σ_m q (γ v)
    have hrel : neutralField S G η X_fr (γ v) =
        neutralField S G η X_mv (γ v) +
          neutralField S G η X_sf (γ v) -
          neutralField S G η X_sm (γ v) := by
      dsimp [X_fr, X_mv, X_sf, X_sm]
      rw [h1, h2]
      abel
    rw [hrel]
    have htri1 := norm_sub_le
      (neutralField S G η X_mv (γ v) + neutralField S G η X_sf (γ v))
      (neutralField S G η X_sm (γ v))
    have htri2 := norm_add_le
      (neutralField S G η X_mv (γ v)) (neutralField S G η X_sf (γ v))
    have htri : ‖neutralField S G η X_mv (γ v) + neutralField S G η X_sf (γ v) -
        neutralField S G η X_sm (γ v)‖ ≤
        ‖neutralField S G η X_mv (γ v)‖ + ‖neutralField S G η X_sf (γ v)‖ +
          ‖neutralField S G η X_sm (γ v)‖ := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖neutralField S G η X_mv (γ v)‖ - ‖neutralField S G η X_sf (γ v)‖),
      sq_nonneg (‖neutralField S G η X_mv (γ v)‖ - ‖neutralField S G η X_sm (γ v)‖),
      sq_nonneg (‖neutralField S G η X_sf (γ v)‖ - ‖neutralField S G η X_sm (γ v)‖)]
  have hi_mv : IntegrableOn (fun v => ‖gradient (smearChart S G η X_mv p) v‖ ^ 2) O volume :=
    (hcont_L X_mv).continuousOn.integrableOn_compact hO
  have hi_sf : IntegrableOn (fun v => ‖gradient (smearChart S G η X_sf p) v‖ ^ 2) O volume :=
    (hcont_L X_sf).continuousOn.integrableOn_compact hO
  have hi_sm : IntegrableOn (fun v => ‖gradient (smearChart S G η X_sm p) v‖ ^ 2) O volume :=
    (hcont_L X_sm).continuousOn.integrableOn_compact hO
  have hi_12 : IntegrableOn
      (fun v => 3 * ‖gradient (smearChart S G η X_mv p) v‖ ^ 2 +
        3 * ‖gradient (smearChart S G η X_sf p) v‖ ^ 2) O volume :=
    (hi_mv.const_mul 3).add (hi_sf.const_mul 3)
  have hi_123 : IntegrableOn
      (fun v => 3 * ‖gradient (smearChart S G η X_mv p) v‖ ^ 2 +
        3 * ‖gradient (smearChart S G η X_sf p) v‖ ^ 2 +
        3 * ‖gradient (smearChart S G η X_sm p) v‖ ^ 2) O volume :=
    hi_12.add (hi_sm.const_mul 3)
  calc
    WardShell.fieldEnergy O (smearChart S G η X_fr p)
      = ∫ v in O, ‖gradient (smearChart S G η X_fr p) v‖ ^ 2 := rfl
    _ ≤ ∫ v in O, (3 * ‖gradient (smearChart S G η X_mv p) v‖ ^ 2 +
          3 * ‖gradient (smearChart S G η X_sf p) v‖ ^ 2 +
          3 * ‖gradient (smearChart S G η X_sm p) v‖ ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          hi_123 (ae_of_all _ hpt)
    _ = 3 * WardShell.fieldEnergy O (smearChart S G η X_mv p) +
          3 * WardShell.fieldEnergy O (smearChart S G η X_sf p) +
          3 * WardShell.fieldEnergy O (smearChart S G η X_sm p) := by
        rw [integral_add hi_12 (hi_sm.const_mul 3),
          integral_add (hi_mv.const_mul 3) (hi_sf.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl

end ThermalCrystals.Ground.FieldWeightedJets

