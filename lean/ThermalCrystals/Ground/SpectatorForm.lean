import ThermalCrystals.Ground.SpectatorFormSlice
import ThermalCrystals.Ground.ColumnRellich
import ThermalCrystals.Ground.EmptyShellForm
import ThermalCrystals.GibbsCountMoment

/-!
# The spectator form on the column space (column layer)

The empty-shell argument states the form bound (FB) for the spectator quadratic form
`V_z = K_spec + V(tag at z) - E₀` on vectors of the column space, and applies it to the tagged
column of the ground ensemble. This file defines that form on `ColumnSpace` and connects it to
the sector-level statements of `ShellGates.lean`, `EmptyShellForm.lean` and to the stress density
of `ColumnRellich.lean`.

A column vector `v` is an `L²` function of `(k, σ, q)`: level, tag spin and spectator
configuration. The measure is counting measure in `(k, σ)`, so every slice `v(k, σ, ·)` is a
vector of the spectator sector (`columnSlice`), and every integral over the column index is a sum
over `(k, σ)` of slice integrals (`hasSum_integral_columnSlices`).

* `columnKinForm v`: the rest (spectator) kinetic form, the sum over slices of the physical `H¹`
  kinetic form `sectorKin`.
* `GroundCell.columnCoulombForm E z v = ∫ |v|² · coulomb(tag at z)`, with the same `coulomb` and
  `tagJoin` as `GroundCell.potentialColumnFun`.
* `GroundCell.spectatorForm E z v = columnKinForm v + E.columnCoulombForm z v - E₀ ‖v‖²`.
* `countForm U v = ∫ (1 + N_U)² |v|²`, with `N_U = taggedCount U` the number of spectators in `U`.
* `SpectatorFormDomain E z v`: antisymmetric `H¹` slices with finite kinetic and Coulomb forms at
  the receiver `z`. The spectator form is meaningful on this domain.
  `SpectatorOperatorDomain E z v` asks in addition that the slices lie in the `H²` graph domain;
  there the kinetic part of each slice is `Re ⟪w, sectorKinOp w⟫`.
* `GroundCell.hasSum_spectatorForm_operator`, `hasSum_countForm`: the slice decompositions. Each
  summand of the first is the right-hand side of `GroundCell.shell_form_lower` at the slice.
  `GroundCell.spectatorForm_lower_of_sector` lifts a sector-level lower bound to the column space.
* `GroundCell.spectatorForm_column`: for almost every tag position `x`,
  `E.spectatorForm x (E.column x) = E.rellichStress x`, and `E.column x` is in the operator domain
  at `x` (`GroundCell.column_mem_operatorDomain`). The kinetic part uses the Fourier slicing
  theorem `ae_tagSlice_restKinOp`.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic

/-! ## Almost everywhere and integrals on the column index -/

section ColumnSlices

variable {S : Lattice} {n : ℕ}

private theorem ae_count_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] {ν : Measure β} [SFinite ν] {P : α × β → Prop}
    (h : ∀ a, ∀ᵐ b ∂ν, P (a, b)) : ∀ᵐ p ∂((Measure.count : Measure α).prod ν), P p := by
  rw [ae_iff]
  have hsub : {p : α × β | ¬ P p} ⊆ ⋃ a, ({a} : Set α) ×ˢ toMeasurable ν {b | ¬ P (a, b)} := by
    rintro ⟨a, b⟩ hp
    exact Set.mem_iUnion.2 ⟨a, Set.mk_mem_prod rfl (subset_toMeasurable _ _ hp)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun a => ?_)
  rw [Measure.prod_prod, measure_toMeasurable, ae_iff.1 (h a), mul_zero]

/-- Almost everywhere on the column index means: for every level and tag spin, almost everywhere
in the spectators. -/
theorem ae_columnMeasure_iff {P : ColumnIndex n → Prop} :
    (∀ᵐ p ∂columnMeasure S n, P p) ↔
      ∀ (k : ℕ) (σ : Fin 2), ∀ᵐ q ∂fermionConfigMeasure S n, P (k, σ, q) := by
  constructor
  · intro h k σ
    have h1 := ae_count_iff.1 (Measure.ae_ae_of_ae_prod h) k
    exact ae_count_iff.1 (Measure.ae_ae_of_ae_prod h1) σ
  · intro h
    exact ae_count_prod fun k => ae_count_prod fun σ => h k σ

private theorem lintegral_columnMeasure {f : ColumnIndex n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂columnMeasure S n =
      ∑' k, ∑ σ : Fin 2, ∫⁻ q, f (k, σ, q) ∂fermionConfigMeasure S n := by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_count]
  refine tsum_congr fun k => ?_
  have hk : Measurable fun z : Fin 2 × (Fin n → Cell × Fin 2) => f (k, z) :=
    hf.comp measurable_prodMk_left
  rw [lintegral_prod _ hk.aemeasurable, lintegral_count, tsum_fintype]

/-- Every slice of an integrable function on the column index is integrable. -/
theorem integrable_columnSlices {G : Type*} [NormedAddCommGroup G]
    {F : ColumnIndex n → G} (hF : Integrable F (columnMeasure S n)) (k : ℕ) (σ : Fin 2) :
    Integrable (fun q => F (k, σ, q)) (fermionConfigMeasure S n) := by
  have h1 := ae_count_iff.1 hF.prod_right_ae k
  exact ae_count_iff.1 h1.prod_right_ae σ

/-- **Fubini on the column index.** The integral of an integrable function is the sum over
levels and tag spins of its slice integrals. -/
theorem hasSum_integral_columnSlices {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : ColumnIndex n → G} (hF : Integrable F (columnMeasure S n)) :
    HasSum (fun k => ∑ σ : Fin 2, ∫ q, F (k, σ, q) ∂fermionConfigMeasure S n)
      (∫ p, F p ∂columnMeasure S n) := by
  have hg := hF.integral_prod_left
  have hsum : Summable fun k : ℕ => ∫ z, F (k, z)
      ∂((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)) :=
    (integrable_count_iff.1 hg).of_norm
  have hk : ∀ k : ℕ, ∫ z, F (k, z)
      ∂((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)) =
        ∑ σ : Fin 2, ∫ q, F (k, σ, q) ∂fermionConfigMeasure S n := by
    intro k
    have h1 := ae_count_iff.1 hF.prod_right_ae k
    rw [integral_prod _ h1, integral_count]
  have htot : ∫ p, F p ∂columnMeasure S n = ∑' k : ℕ, ∫ z, F (k, z)
      ∂((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)) := by
    rw [columnMeasure, integral_prod _ hF, integral_countable hg]
    refine tsum_congr fun k => ?_
    simp [measureReal_def]
  rw [htot]
  simpa only [hk] using hsum.hasSum

/-! ## Slices of a column vector -/

/-- Every slice of a column vector is square integrable in the spectators. -/
theorem memLp_columnSlice (v : ColumnSpace S n) (k : ℕ) (σ : Fin 2) :
    MemLp (fun q => v (k, σ, q)) 2 (fermionConfigMeasure S n) := by
  have hm : Measurable fun q : Fin n → Cell × Fin 2 => ((k, σ, q) : ColumnIndex n) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  refine (memLp_two_iff_lintegral
    ((Lp.stronglyMeasurable v).comp_measurable hm).aestronglyMeasurable).2 ?_
  have hfin : ∫⁻ p, ‖v p‖ₑ ^ 2 ∂columnMeasure S n < ∞ :=
    (memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  rw [lintegral_columnMeasure ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2)] at hfin
  refine lt_of_le_of_lt ?_ hfin
  refine le_trans ?_ (le_tsum _ k)
  exact Finset.single_le_sum (f := fun σ : Fin 2 => ∫⁻ q, ‖v (k, σ, q)‖ₑ ^ 2
    ∂fermionConfigMeasure S n) (fun _ _ => zero_le) (Finset.mem_univ σ)

/-- The slice `v(k, σ, ·)` of a column vector, as a vector of the spectator sector. -/
def columnSlice (v : ColumnSpace S n) (k : ℕ) (σ : Fin 2) : SpaceSpinL2 S n :=
  (memLp_columnSlice v k σ).toLp _

/-- The slice `(k, σ)` is represented by `q ↦ v (k, σ, q)`. -/
theorem columnSlice_ae (v : ColumnSpace S n) (k : ℕ) (σ : Fin 2) :
    ⇑(columnSlice v k σ) =ᵐ[fermionConfigMeasure S n] fun q => v (k, σ, q) :=
  (memLp_columnSlice v k σ).coeFn_toLp

/-- Slices can be read from any almost-everywhere representative of the column vector. -/
theorem columnSlice_congr {v : ColumnSpace S n} {f : ColumnIndex n → ℂ}
    (h : ⇑v =ᵐ[columnMeasure S n] f) (k : ℕ) (σ : Fin 2) :
    ⇑(columnSlice v k σ) =ᵐ[fermionConfigMeasure S n] fun q => f (k, σ, q) :=
  (columnSlice_ae v k σ).trans (ae_columnMeasure_iff.1 h k σ)

private theorem lp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := norm_sq_toLp (Lp.memLp f)
  rwa [Lp.toLp_coeFn] at h

private theorem integrable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

/-- The squared norm of a column vector is the sum of the squared norms of its slices. -/
theorem hasSum_norm_sq_columnSlice (v : ColumnSpace S n) :
    HasSum (fun k => ∑ σ : Fin 2, ‖columnSlice v k σ‖ ^ 2) (‖v‖ ^ 2) := by
  have h := hasSum_integral_columnSlices (integrable_norm_sq v)
  rw [← lp_norm_sq] at h
  refine h.congr_fun fun k => Finset.sum_congr rfl fun σ _ => ?_
  rw [lp_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [columnSlice_ae v k σ] with q hq
  rw [hq]

/-- The inner product of two column vectors is the sum of the inner products of their slices. -/
theorem hasSum_inner_columnSlice (v w : ColumnSpace S n) :
    HasSum (fun k => ∑ σ : Fin 2, inner ℂ (columnSlice v k σ) (columnSlice w k σ))
      (inner ℂ v w) := by
  have h := hasSum_integral_columnSlices (L2.integrable_inner (𝕜 := ℂ) v w)
  rw [← L2.inner_def] at h
  refine h.congr_fun fun k => Finset.sum_congr rfl fun σ _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [columnSlice_ae v k σ, columnSlice_ae w k σ] with q h1 h2
  rw [h1, h2]

/-! ## The count form -/

/-- **The count form** `∫ (1 + N_U)² |v|²`, where `N_U = taggedCount U` is the number of
spectators (of either spin) with position in `U`. -/
def countForm (U : Set Cell) (v : ColumnSpace S n) : ℝ :=
  ∫ p, (1 + taggedCount U p.2.2) ^ 2 * ‖v p‖ ^ 2 ∂columnMeasure S n

private theorem countTag_nonneg (U : Set Cell) (q : Fin n → Cell × Fin 2) :
    0 ≤ taggedCount U q := by
  unfold taggedCount regionTagCount
  exact Nat.cast_nonneg _

private theorem countTag_le (U : Set Cell) (q : Fin n → Cell × Fin 2) : taggedCount U q ≤ n := by
  classical
  unfold taggedCount regionTagCount
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- The count weight on the column index is measurable. -/
theorem measurable_countWeight {U : Set Cell} (hU : MeasurableSet U) :
    Measurable fun p : ColumnIndex n => (1 + taggedCount U p.2.2) ^ 2 :=
  (((measurable_taggedCount hU).comp (measurable_snd.comp measurable_snd)).const_add 1).pow_const 2

private theorem countWeight_bounds (U : Set Cell) (q : Fin n → Cell × Fin 2) :
    1 ≤ (1 + taggedCount U q) ^ 2 ∧ (1 + taggedCount U q) ^ 2 ≤ (1 + (n : ℝ)) ^ 2 := by
  have h0 := countTag_nonneg U q
  have h1 := countTag_le U q
  constructor
  · nlinarith
  · exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The integrand of the count form is integrable: `N_U ≤ n`. -/
theorem integrable_countForm {U : Set Cell} (hU : MeasurableSet U) (v : ColumnSpace S n) :
    Integrable (fun p : ColumnIndex n => (1 + taggedCount U p.2.2) ^ 2 * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
  refine (integrable_norm_sq v).bdd_mul (c := (1 + (n : ℝ)) ^ 2)
    (measurable_countWeight hU).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (countWeight_bounds U p.2.2).2

/-- The count form is nonnegative. -/
theorem countForm_nonneg (U : Set Cell) (v : ColumnSpace S n) : 0 ≤ countForm U v :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The count form dominates the mass: `1 ≤ (1 + N_U)²`. -/
theorem norm_sq_le_countForm {U : Set Cell} (hU : MeasurableSet U) (v : ColumnSpace S n) :
    ‖v‖ ^ 2 ≤ countForm U v := by
  rw [lp_norm_sq, countForm]
  refine integral_mono (integrable_norm_sq v) (integrable_countForm hU v) fun p => ?_
  have h := (countWeight_bounds U p.2.2).1
  have h0 := sq_nonneg ‖v p‖
  simp only
  nlinarith

/-- The count form is at most `(1 + n)² ‖v‖²`: `N_U ≤ n`. -/
theorem countForm_le {U : Set Cell} (hU : MeasurableSet U) (v : ColumnSpace S n) :
    countForm U v ≤ (1 + (n : ℝ)) ^ 2 * ‖v‖ ^ 2 := by
  rw [lp_norm_sq, countForm, ← integral_const_mul]
  refine integral_mono (integrable_countForm hU v) ((integrable_norm_sq v).const_mul _) fun p => ?_
  exact mul_le_mul_of_nonneg_right (countWeight_bounds U p.2.2).2 (sq_nonneg _)

/-- **Slice decomposition of the count form.** -/
theorem hasSum_countForm {U : Set Cell} (hU : MeasurableSet U) (v : ColumnSpace S n) :
    HasSum (fun k => ∑ σ : Fin 2, ∫ q, (1 + taggedCount U q) ^ 2 * ‖columnSlice v k σ q‖ ^ 2
      ∂fermionConfigMeasure S n) (countForm U v) := by
  refine (hasSum_integral_columnSlices (integrable_countForm hU v)).congr_fun fun k =>
    Finset.sum_congr rfl fun σ _ => ?_
  refine integral_congr_ae ?_
  filter_upwards [columnSlice_ae v k σ] with q hq
  rw [hq]

/-- The count weight of a slice is integrable. -/
theorem integrable_countWeight_slice {U : Set Cell} (hU : MeasurableSet U) (w : SpaceSpinL2 S n) :
    Integrable (fun q => (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2) (fermionConfigMeasure S n) := by
  refine (integrable_norm_sq w).bdd_mul (c := (1 + (n : ℝ)) ^ 2)
    (((measurable_taggedCount hU).const_add 1).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (countWeight_bounds U q).2

/-! ## The kinetic form -/

/-- **The rest (spectator) kinetic form of a column vector**: the sum over levels and tag spins
of the physical `H¹` kinetic form of the slices. On `H²` slices each summand is
`Re ⟪w, sectorKinOp S w h⟫` (`re_sectorKin_eq`). -/
def columnKinForm (v : ColumnSpace S n) : ℝ :=
  ∑' k, ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re

/-- On the `H²` graph domain the kinetic form is the expectation of the kinetic operator. -/
theorem re_sectorKin_eq (w : SpaceSpinL2 S n) (hw : sectorMemH2 S w) :
    (sectorKin S w w).re = (inner ℂ w (sectorKinOp S w hw)).re := by
  rw [sectorKin_eq_inner_kinOp S w w hw.memH1 hw]

/-! ## Multiplication of a column vector by a spectator multiplier -/

private theorem memLp_columnMult (g : Rep n) (v : ColumnSpace S n) :
    MemLp (fun p : ColumnIndex n => (g p.2.2 : ℂ) * v p) 2 (columnMeasure S n) := by
  have hg : Measurable fun p : ColumnIndex n => (g p.2.2 : ℂ) :=
    Complex.measurable_ofReal.comp
      (g.continuous.measurable.comp (measurable_snd.comp measurable_snd))
  refine (Lp.memLp v).of_le_mul (c := ‖g‖)
    (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) (ae_of_all _ fun p => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm p.2.2) (norm_nonneg _)

/-- Multiplication of a column vector by a real continuous multiplier of the spectator
configuration: `(g · v)(k, σ, q) = g q · v(k, σ, q)`. -/
def columnMult (S : Lattice) (g : Rep n) (v : ColumnSpace S n) : ColumnSpace S n :=
  (memLp_columnMult g v).toLp _

/-- The gated column vector is represented by `p ↦ g p.2.2 * v p`. -/
theorem columnMult_ae (g : Rep n) (v : ColumnSpace S n) :
    ⇑(columnMult S g v) =ᵐ[columnMeasure S n] fun p => (g p.2.2 : ℂ) * v p :=
  (memLp_columnMult g v).coeFn_toLp

/-- The slices of a gated column vector are the gated slices. -/
theorem columnSlice_columnMult (g : Rep n) (v : ColumnSpace S n) (k : ℕ) (σ : Fin 2) :
    columnSlice (columnMult S g v) k σ = mult S g (columnSlice v k σ) := by
  apply Lp.ext
  filter_upwards [columnSlice_congr (columnMult_ae g v) k σ, mult_ae S g (columnSlice v k σ),
    columnSlice_ae v k σ] with q h1 h2 h3
  rw [h1, h2, h3]

/-- If the slices of `v` are in the `H²` graph domain and their kinetic images are the slices of
a column vector `R` (so `R = K_spec v` in the column space), the kinetic form of `v` is
`Re ⟪v, R⟫`, as a convergent sum over the slices. -/
theorem hasSum_columnKinForm_of_kinOp {v R : ColumnSpace S n}
    (h : ∀ (k : ℕ) (σ : Fin 2), ∃ h2 : sectorMemH2 S (columnSlice v k σ),
      sectorKinOp S (columnSlice v k σ) h2 = columnSlice R k σ) :
    HasSum (fun k => ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re)
      (inner ℂ v R).re := by
  have hs := Complex.reCLM.hasSum (hasSum_inner_columnSlice v R)
  refine hs.congr_fun fun k => ?_
  rw [Complex.reCLM_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨h2, hK⟩ := h k σ
  rw [re_sectorKin_eq _ h2, hK]

/-- The value form of `hasSum_columnKinForm_of_kinOp`: `columnKinForm v = Re ⟪v, R⟫` when the
kinetic images of the slices of `v` are the slices of `R`. -/
theorem columnKinForm_eq_re_inner {v R : ColumnSpace S n}
    (h : ∀ (k : ℕ) (σ : Fin 2), ∃ h2 : sectorMemH2 S (columnSlice v k σ),
      sectorKinOp S (columnSlice v k σ) h2 = columnSlice R k σ) :
    columnKinForm v = (inner ℂ v R).re :=
  (hasSum_columnKinForm_of_kinOp h).tsum_eq

private theorem graph_smul (c : ℂ) {t : SpaceSpinL2 S n} (ht : sectorMemH2 S t) :
    ∃ h : sectorMemH2 S (c • t), sectorKinOp S (c • t) h = c • sectorKinOp S t ht := by
  apply GateKinetic.graph_of_coeff
  intro s m
  have e1 : sectorCoeff S (c • sectorKinOp S t ht) s m =
      c * sectorCoeff S (sectorKinOp S t ht) s m := inner_smul_right _ _ _
  have e2 : sectorCoeff S (c • t) s m = c * sectorCoeff S t s m := inner_smul_right _ _ _
  rw [e1, e2, sectorCoeff_kinOp]
  ring

private theorem inner_ofReal_mul_self (r : ℝ) (a : ℂ) :
    inner ℂ a ((r : ℂ) * a) = ((r * ‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [show (r : ℂ) * a = (r : ℂ) • a from rfl, inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

end ColumnSlices

/-! ## The spectator form on a ground cell -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- `coulomb` reads positions only, so the spin of the tag is irrelevant. With tag spin `0` the
right-hand side is the receiver potential of the empty-shell bound,
`fun q => coulomb M l hl G (tagJoin (particles_succ M hl) ((z, 0), q))`. -/
theorem coulomb_tagJoin_spin (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (z : Cell)
    (σ : Fin 2) (q : Fin (spectators M l) → Cell × Fin 2) :
    coulomb M l hl G (tagJoin (particles_succ M hl) ((z, σ), q)) =
      coulomb M l hl G (tagJoin (particles_succ M hl) ((z, 0), q)) := by
  classical
  have hfst : ∀ i, (tagJoin (particles_succ M hl) ((z, σ), q) i).1 =
      (tagJoin (particles_succ M hl) ((z, 0), q) i).1 := fun i => by
    simp only [tagJoin_apply]
    cases Fin.cast (particles_succ M hl) i using Fin.cases with
    | zero => rfl
    | succ m => rfl
  unfold coulomb
  simp only [hfst]

section Forms

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l
local notation "NN" => M.q * l ^ 3

/-- **The Coulomb form of a column vector with the tag at `z`**: `∫ |v|² · V(tag at z)`, with the
conducting-Ewald energy `coulomb` of the `N`-electron configuration `tagJoin ((z, σ), q)`, as in
`GroundCell.potentialColumnFun`. -/
def GroundCell.columnCoulombForm (E : GroundCell M l hl) (z : Cell) (v : ColumnSpace S n) : ℝ :=
  ∫ p, coulomb M l hl E.cell.green (tagJoin hN ((z, p.2.1), p.2.2)) * ‖v p‖ ^ 2
    ∂columnMeasure S n

/-- **The spectator form** `⟪v, (K_spec + V_z - E₀) v⟫` of a column vector, with the tag
(receiver) at `z`: rest kinetic form plus Coulomb form minus `E₀ ‖v‖²`. It is meaningful on
`SpectatorFormDomain E z`. -/
def GroundCell.spectatorForm (E : GroundCell M l hl) (z : Cell) (v : ColumnSpace S n) : ℝ :=
  columnKinForm v + E.columnCoulombForm z v - E.groundEnergy * ‖v‖ ^ 2

/-- **Form domain of the spectator form at the receiver `z`**: every slice is antisymmetric in
the spectators and in the physical `H¹` form domain, and the rest kinetic form and the Coulomb
form with the tag at `z` are finite. -/
structure SpectatorFormDomain (E : GroundCell M l hl) (z : Cell) (v : ColumnSpace S n) :
    Prop where
  /-- Every slice is antisymmetric in the spectators. -/
  fermion : ∀ (k : ℕ) (σ : Fin 2), columnSlice v k σ ∈ FermionSpace S n
  /-- Every slice is in the physical `H¹` form domain. -/
  memH1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice v k σ)
  /-- The rest kinetic form is finite. -/
  kin_summable : Summable fun k =>
    ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re
  /-- The Coulomb form with the tag at `z` is finite. -/
  coulomb_integrable : Integrable (fun p : ColumnIndex n =>
    coulomb M l hl E.cell.green (tagJoin hN ((z, p.2.1), p.2.2)) * ‖v p‖ ^ 2) (columnMeasure S n)

/-- **Operator domain of the spectator form at the receiver `z`**: the form domain with every
slice in the physical `H²` graph domain. The sector-level variational principle
(`GroundCell.variational_lower`) and form bound (`GroundCell.shell_form_lower`) apply to each
slice. -/
structure SpectatorOperatorDomain (E : GroundCell M l hl) (z : Cell) (v : ColumnSpace S n) : Prop
    extends SpectatorFormDomain E z v where
  /-- Every slice is in the physical `H²` graph domain. -/
  memH2 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH2 S (columnSlice v k σ)

/-! ### Slice decompositions -/

/-- **Slice decomposition of the Coulomb form.** The tag spin of each slice is rewritten to `0`
(`coulomb_tagJoin_spin`), so each summand is the integral of the receiver potential against
the slice density. -/
theorem GroundCell.hasSum_columnCoulombForm (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n}
    (h : Integrable (fun p : ColumnIndex n =>
      coulomb M l hl E.cell.green (tagJoin hN ((z, p.2.1), p.2.2)) * ‖v p‖ ^ 2)
      (columnMeasure S n)) :
    HasSum (fun k => ∑ σ : Fin 2, ∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) *
      ‖columnSlice v k σ q‖ ^ 2 ∂fermionConfigMeasure S n) (E.columnCoulombForm z v) := by
  refine (hasSum_integral_columnSlices h).congr_fun fun k => Finset.sum_congr rfl fun σ _ => ?_
  refine integral_congr_ae ?_
  filter_upwards [columnSlice_ae v k σ] with q hq
  rw [hq, coulomb_tagJoin_spin M l hl E.cell.green z σ q]

/-- **Slice decomposition of the spectator form on the form domain.** -/
theorem GroundCell.hasSum_spectatorForm (E : GroundCell M l hl) {z : Cell} {v : ColumnSpace S n}
    (hv : SpectatorFormDomain E z v) :
    HasSum (fun k => ∑ σ : Fin 2,
      ((sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re +
        (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖columnSlice v k σ q‖ ^ 2
          ∂fermionConfigMeasure S n) -
        E.groundEnergy * ‖columnSlice v k σ‖ ^ 2)) (E.spectatorForm z v) := by
  have h1 := hv.kin_summable.hasSum
  have h2 := E.hasSum_columnCoulombForm hv.coulomb_integrable
  have h3 := (hasSum_norm_sq_columnSlice v).mul_left E.groundEnergy
  refine ((h1.add h2).sub h3).congr_fun fun k => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Slice decomposition of the spectator form on the operator domain.** Each summand is the
sector form `Re ⟪w, K w⟫ + ∫ U_z |w|² - E₀ ‖w‖²` of the slice `w = columnSlice v k σ`, with the
receiver potential `U_z q = coulomb (tagJoin ((z, 0), q))`: the right-hand side of
`GroundCell.shell_form_lower`. -/
theorem GroundCell.hasSum_spectatorForm_operator (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n} (hv : SpectatorOperatorDomain E z v) :
    HasSum (fun k => ∑ σ : Fin 2,
      ((inner ℂ (columnSlice v k σ) (sectorKinOp S (columnSlice v k σ) (hv.memH2 k σ))).re +
        (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖columnSlice v k σ q‖ ^ 2
          ∂fermionConfigMeasure S n) -
        E.groundEnergy * ‖columnSlice v k σ‖ ^ 2)) (E.spectatorForm z v) := by
  refine (E.hasSum_spectatorForm hv.toSpectatorFormDomain).congr_fun fun k =>
    Finset.sum_congr rfl fun σ _ => ?_
  rw [re_sectorKin_eq _ (hv.memH2 k σ)]

/-- **Column lift of a sector form bound.** A lower bound `-C ∫ (1 + N_U)² |w|²` for the sector
form of every antisymmetric spectator vector `w` of the `H²` graph domain gives
`-C · countForm U v ≤ spectatorForm z v` on the operator domain. -/
theorem GroundCell.spectatorForm_lower_of_sector (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n} (hv : SpectatorOperatorDomain E z v) {U : Set Cell}
    (hU : MeasurableSet U) {C : ℝ}
    (h : ∀ (w : SpaceSpinL2 S n), w ∈ FermionSpace S n → ∀ hw : sectorMemH2 S w,
      -C * ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
            ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2) :
    -C * countForm U v ≤ E.spectatorForm z v := by
  have h1 := (hasSum_countForm hU v).mul_left (-C)
  have h2 := E.hasSum_spectatorForm_operator hv
  refine hasSum_le (fun k => ?_) h1 h2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ => h _ (hv.fermion k σ) (hv.memH2 k σ)

/-! ### The ground column -/

/-- **Slices of a level column.** For almost every tag position, the slice `(k, σ)` of the column
of a family `h` is the weighted tagged slice `√(w_k N) · h_k((x, σ), ·)`. -/
theorem GroundCell.ae_columnSlice_levelColumn (E : GroundCell M l hl)
    (h : ℕ → SpaceSpinL2 S NN) :
    ∀ᵐ x ∂cellMeasure S, ∀ (k : ℕ) (σ : Fin 2),
      columnSlice (E.levelColumn h x) k σ =
        (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) • tagSlice S hN (h k) (x, σ) := by
  have hmem := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable h)
    (E.levelColumnFun_lintegral_lt_top h)
  have hsl : ∀ᵐ x ∂cellMeasure S, ∀ (k : ℕ) (σ : Fin 2),
      ⇑(tagSlice S hN (h k) (x, σ)) =ᵐ[fermionConfigMeasure S n]
        fun q => h k (tagJoin hN ((x, σ), q)) :=
    ae_all_iff.2 fun k => ae_tagSlice_coeFn S hN (h k)
  filter_upwards [hmem, hsl] with x hx hs k σ
  apply Lp.ext
  have hc : ⇑(E.levelColumn h x) =ᵐ[columnMeasure S n] E.levelColumnFun h x := coeFn_curryL2 hx
  filter_upwards [columnSlice_congr hc k σ,
    Lp.coeFn_smul (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) (tagSlice S hN (h k) (x, σ)),
    hs k σ] with q h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  rfl

/-- For almost every tag position the potential column entries are square integrable, by the
graph equation of the weighted levels. So `E.potentialColumn x` is represented by
`E.potentialColumnFun x`. -/
theorem GroundCell.ae_potentialColumnFun_memLp (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure S, MemLp (E.potentialColumnFun x) 2 (columnMeasure S n) := by
  have hk : ∀ k, ∀ᵐ x ∂cellMeasure S, ∀ᵐ z ∂(Measure.count.prod (fermionConfigMeasure S n)),
      E.levelColumnFun (fun k => tagKinOp S (tagSlot hN) (E.cell.ψ k)) x (k, z) +
        E.levelColumnFun (fun k => restKinOp S (tagSlot hN) (E.cell.ψ k)) x (k, z) +
          E.potentialColumnFun x (k, z) = (E.groundEnergy : ℂ) * E.columnFun x (k, z) := by
    intro k
    by_cases hw : E.weight k = 0
    · exact ae_of_all _ fun x => ae_of_all _ fun z => by
        simp [GroundCell.levelColumnFun, GroundCell.potentialColumnFun, GroundCell.columnFun, hw]
    · have hsplit : ∀ᵐ c ∂fermionConfigMeasure S NN,
          sectorKinOp S (E.cell.ψ k) (E.cell.graph k) c =
            tagKinOp S (tagSlot hN) (E.cell.ψ k) c + restKinOp S (tagSlot hN) (E.cell.ψ k) c := by
        rw [sectorKinOp_split S (tagSlot hN) (E.cell.graph k)]
        exact Lp.coeFn_add _ _
      filter_upwards [E.graph_slice hw, ae_tagSlice S hN hsplit] with x h1 h2
      filter_upwards [h1, h2] with z e1 e2
      simp only [GroundCell.levelColumnFun, GroundCell.potentialColumnFun, GroundCell.columnFun]
      rw [e2] at e1
      linear_combination (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) * e1
  have hT := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable _)
    (E.levelColumnFun_lintegral_lt_top fun k => tagKinOp S (tagSlot hN) (E.cell.ψ k))
  have hR := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable _)
    (E.levelColumnFun_lintegral_lt_top fun k => restKinOp S (tagSlot hN) (E.cell.ψ k))
  have hC := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable _)
    (E.levelColumnFun_lintegral_lt_top E.cell.ψ)
  filter_upwards [ae_all_iff.2 hk, hT, hR, hC] with x hx hTx hRx hCx
  have heq : ∀ᵐ p ∂columnMeasure S n,
      E.levelColumnFun (fun k => tagKinOp S (tagSlot hN) (E.cell.ψ k)) x p +
        E.levelColumnFun (fun k => restKinOp S (tagSlot hN) (E.cell.ψ k)) x p +
          E.potentialColumnFun x p = (E.groundEnergy : ℂ) * E.columnFun x p :=
    ae_columnMeasure (P := fun p =>
      E.levelColumnFun (fun k => tagKinOp S (tagSlot hN) (E.cell.ψ k)) x p +
        E.levelColumnFun (fun k => restKinOp S (tagSlot hN) (E.cell.ψ k)) x p +
          E.potentialColumnFun x p = (E.groundEnergy : ℂ) * E.columnFun x p) hx
  refine ((hCx.const_smul (E.groundEnergy : ℂ)).sub (hTx.add hRx)).ae_eq ?_
  filter_upwards [heq] with p hp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : E.levelColumnFun E.cell.ψ x p = E.columnFun x p := rfl
  rw [this]
  linear_combination -hp

/-- The Coulomb form of the ground column at its own tag position: finiteness and the identity
with the potential column. -/
private theorem GroundCell.ae_coulomb_column (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure S,
      Integrable (fun p : ColumnIndex n =>
        coulomb M l hl E.cell.green (tagJoin hN ((x, p.2.1), p.2.2)) * ‖(E.column x) p‖ ^ 2)
        (columnMeasure S n) ∧
      E.columnCoulombForm x (E.column x) = (inner ℂ (E.column x) (E.potentialColumn x)).re := by
  have hC := ae_memLp_slice E.columnFun_stronglyMeasurable
    (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)
  filter_upwards [E.ae_potentialColumnFun_memLp, hC] with x hV hCx
  have hF : ⇑(E.column x) =ᵐ[columnMeasure S n] E.columnFun x := coeFn_curryL2 hCx
  have hP : ⇑(E.potentialColumn x) =ᵐ[columnMeasure S n] E.potentialColumnFun x :=
    coeFn_curryL2 hV
  have hpt : (fun p => inner ℂ ((E.column x) p) ((E.potentialColumn x) p))
      =ᵐ[columnMeasure S n] fun p =>
        ((coulomb M l hl E.cell.green (tagJoin hN ((x, p.2.1), p.2.2)) *
          ‖(E.column x) p‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hF, hP] with p h1 h2
    have hb : (E.potentialColumn x) p =
        (coulomb M l hl E.cell.green (tagJoin hN ((x, p.2.1), p.2.2)) : ℂ) * (E.column x) p := by
      rw [h2, h1]
      simp only [GroundCell.potentialColumnFun, GroundCell.columnFun]
      ring
    rw [hb, inner_ofReal_mul_self]
  have hint : Integrable (fun p : ColumnIndex n =>
      coulomb M l hl E.cell.green (tagJoin hN ((x, p.2.1), p.2.2)) * ‖(E.column x) p‖ ^ 2)
      (columnMeasure S n) := by
    have h := ((L2.integrable_inner (𝕜 := ℂ) (E.column x) (E.potentialColumn x)).congr hpt).re
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨hint, ?_⟩
  rw [L2.inner_def, integral_congr_ae hpt, integral_complex_ofReal, Complex.ofReal_re]
  rfl

/-- The slices of the ground column are antisymmetric vectors of the `H²` graph domain, and
their kinetic images are the slices of the rest kinetic column: the Fourier slicing theorem
`ae_tagSlice_restKinOp` at every level. -/
theorem GroundCell.ae_columnSlice_column (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure S, ∀ (k : ℕ) (σ : Fin 2),
      columnSlice (E.column x) k σ ∈ FermionSpace S n ∧
      ∃ h : sectorMemH2 S (columnSlice (E.column x) k σ),
        sectorKinOp S (columnSlice (E.column x) k σ) h =
          columnSlice (E.restKinColumn x) k σ := by
  have h1 := E.ae_columnSlice_levelColumn E.cell.ψ
  have h2 := E.ae_columnSlice_levelColumn fun k => restKinOp S (tagSlot hN) (E.cell.ψ k)
  have h3 : ∀ᵐ x ∂cellMeasure S, ∀ (k : ℕ) (σ : Fin 2),
      ∃ h : sectorMemH2 S (tagSlice S hN (E.cell.ψ k) (x, σ)),
        sectorKinOp S (tagSlice S hN (E.cell.ψ k) (x, σ)) h =
          tagSlice S hN (restKinOp S (tagSlot hN) (E.cell.ψ k)) (x, σ) :=
    ae_all_iff.2 fun k => ae_tagSlice_restKinOp S hN (E.cell.graph k)
  have h4 : ∀ᵐ x ∂cellMeasure S, ∀ (k : ℕ) (σ : Fin 2),
      tagSlice S hN (E.cell.ψ k) (x, σ) ∈ FermionSpace S n :=
    ae_all_iff.2 fun k => ae_tagSlice_mem_fermionSpace S hN (E.member_fermion k)
  filter_upwards [h1, h2, h3, h4] with x e1 e2 e3 e4 k σ
  have e1' : columnSlice (E.column x) k σ =
      (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) • tagSlice S hN (E.cell.ψ k) (x, σ) := e1 k σ
  have e2' : columnSlice (E.restKinColumn x) k σ = (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) •
      tagSlice S hN (restKinOp S (tagSlot hN) (E.cell.ψ k)) (x, σ) := e2 k σ
  rw [e1', e2']
  obtain ⟨ht, hK⟩ := e3 k σ
  refine ⟨Submodule.smul_mem _ _ (e4 k σ), ?_⟩
  obtain ⟨h, hh⟩ := graph_smul (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) ht
  exact ⟨h, hh.trans (by rw [hK])⟩

/-- The kinetic part of the stress density: for almost every tag position the rest kinetic form
of the ground column is `Re ⟪F x, K_spec F x⟫` with the rest kinetic column of
`ColumnGraph.lean`. -/
theorem GroundCell.columnKinForm_column (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure S,
      columnKinForm (E.column x) = (inner ℂ (E.column x) (E.restKinColumn x)).re := by
  filter_upwards [E.ae_columnSlice_column] with x hx
  exact columnKinForm_eq_re_inner fun k σ => (hx k σ).2

/-- The Coulomb part of the stress density: for almost every tag position the Coulomb form of
the ground column at its own tag position is `Re ⟪F x, V_x F x⟫` with the potential column of
`ColumnGraph.lean`. -/
theorem GroundCell.columnCoulombForm_column (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure S,
      E.columnCoulombForm x (E.column x) = (inner ℂ (E.column x) (E.potentialColumn x)).re := by
  filter_upwards [E.ae_coulomb_column] with x hx
  exact hx.2

/-- **`spectatorForm_column`.** For almost every tag position `x`, the spectator form of the
ground column at the receiver `x` is the stress density `S(x) = Re ⟪F x, (K_spec + V_x - E₀) F x⟫`
of `ColumnRellich.lean`. -/
theorem GroundCell.spectatorForm_column (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure S, E.spectatorForm x (E.column x) = E.rellichStress x := by
  filter_upwards [E.columnKinForm_column, E.columnCoulombForm_column] with x h1 h2
  rw [GroundCell.spectatorForm, GroundCell.rellichStress, inner_add_right, Complex.add_re, h1, h2]

/-- **The ground column is in the operator domain** at its own tag position, for almost every
tag position. -/
theorem GroundCell.column_mem_operatorDomain (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure S, SpectatorOperatorDomain E x (E.column x) := by
  filter_upwards [E.ae_columnSlice_column, E.ae_coulomb_column] with x hx hc
  exact
    { fermion := fun k σ => (hx k σ).1
      memH1 := fun k σ => (hx k σ).2.fst.memH1
      kin_summable := (hasSum_columnKinForm_of_kinOp fun k σ => (hx k σ).2).summable
      coulomb_integrable := hc.1
      memH2 := fun k σ => (hx k σ).2.fst }

/-! ### Gates and the IMS localization formula -/

/-! ### Use of the column lift

Two checks of the quantifier shape consumed by the form bound: a sector-level bound that holds
for every antisymmetric `H²` spectator vector lifts to every vector of the operator domain at
every receiver `z`, and in particular to the ground column on the almost-everywhere set of
`GroundCell.column_mem_operatorDomain`. -/

example (E : GroundCell M l hl) {U : Set Cell} (hU : MeasurableSet U) {C : ℝ} (z : Cell)
    (h : ∀ (w : SpaceSpinL2 S n), w ∈ FermionSpace S n → ∀ hw : sectorMemH2 S w,
      -C * ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
            ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2) :
    ∀ v : ColumnSpace S n, SpectatorOperatorDomain E z v →
      -C * countForm U v ≤ E.spectatorForm z v :=
  fun _ hv => E.spectatorForm_lower_of_sector hv hU h

example (E : GroundCell M l hl) {U : Set Cell} (hU : MeasurableSet U) {C : ℝ}
    (h : ∀ z : Cell, ∀ (w : SpaceSpinL2 S n), w ∈ FermionSpace S n → ∀ hw : sectorMemH2 S w,
      -C * ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
            ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2) :
    ∀ᵐ x ∂cellMeasure S, -C * countForm U (E.column x) ≤ E.rellichStress x := by
  filter_upwards [E.column_mem_operatorDomain, E.spectatorForm_column] with x hx hS
  rw [← hS]
  exact E.spectatorForm_lower_of_sector hx hU (h x)

end Forms

end ThermalCrystals.Ground
