module

public import ThermalCrystals.Ground.TaggedGraph
public import ThermalCrystals.Ground.TagKinetic
public import ThermalCrystals.Ground.GroundDensity
public import ThermalCrystals.L2Norm

/-!
# The equation for the column and its gradient

The column `F` of a ground state holds one electron, the tag, at `x`. Its entries are
`√(w_k N) ψ_k((x, σ), q)`, indexed by the eigenfunction `k`, the spin `σ` of the tag and the
configuration `q` of the spectators. More generally `GroundCell.levelColumn E h` is the column made
from a family `h_k` of functions of `N` electrons, and its squared norm integrates to
`N ∑ₖ w_k ‖h_k‖²`.

* `GroundCell.column_graph`: for almost every `x`, `-½Δ_x F + K F + V_x F = E₀ F` in the column space.
  The three terms are `tagKinColumn`, `restKinColumn` (the kinetic energy of the spectators) and
  `potentialColumn` (the Coulomb energy with the tag at `x`).
* `GroundCell.columnGrad E a`: the derivative of `F` in the direction `a`. The integral of
  `∑ₐ ‖∂ₐF‖²` is twice the kinetic energy of the tag (`GroundCell.lintegral_columnGrad`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

namespace ThermalCrystals.Ground

open Interacting

/-! ## Two almost-everywhere transfers -/

/-- An a.e. statement on `N`-electron configurations holds on almost every tagged slice. -/
theorem ae_tagSlice (S : Lattice) {N n : ℕ} (hN : N = n + 1)
    {P : (Fin N → Cell × Fin 2) → Prop} (h : ∀ᵐ c ∂fermionConfigMeasure S N, P c) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ z ∂(Measure.count.prod (fermionConfigMeasure S n)),
      P (tagJoin hN ((x, z.1), z.2)) := by
  have h₁ : ∀ᵐ w ∂((spaceSpinMeasure S).prod (fermionConfigMeasure S n)), P (tagJoin hN w) :=
    (measurePreserving_tagJoin S hN).quasiMeasurePreserving.ae h
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Cell) (β := Fin 2) (γ := Fin n → Cell × Fin 2)).symm
      ((cellMeasure S).prod (Measure.count.prod (fermionConfigMeasure S n)))
      (((cellMeasure S).prod Measure.count).prod (fermionConfigMeasure S n)) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc (cellMeasure S) Measure.count
      (fermionConfigMeasure S n))
  have h₂ : ∀ᵐ p ∂((cellMeasure S).prod (Measure.count.prod (fermionConfigMeasure S n))),
      P (tagJoin hN ((p.1, p.2.1), p.2.2)) := by
    have h := hassoc.quasiMeasurePreserving.ae h₁
    filter_upwards [h] with p hp
    exact hp
  exact Measure.ae_ae_of_ae_prod h₂

/-- A property holds almost everywhere for the column index if it does so for every eigenfunction.
-/
theorem ae_columnMeasure {S : Lattice} {n : ℕ} {P : ColumnIndex n → Prop}
    (h : ∀ k, ∀ᵐ z ∂(Measure.count.prod (fermionConfigMeasure S n)), P (k, z)) :
    ∀ᵐ p ∂columnMeasure S n, P p := by
  rw [ae_iff]
  have hsub : {p : ColumnIndex n | ¬ P p} ⊆
      ⋃ k, ({k} : Set ℕ) ×ˢ toMeasurable (Measure.count.prod (fermionConfigMeasure S n))
        {z | ¬ P (k, z)} := by
    rintro ⟨k, z⟩ hp
    exact Set.mem_iUnion.2 ⟨k, Set.mk_mem_prod rfl (subset_toMeasurable _ _ hp)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [Measure.prod_prod, measure_toMeasurable, ae_iff.1 (h k), mul_zero]

/-- The column measure is separable. -/
instance columnMeasure_isSeparable (S : Lattice) (n : ℕ) : IsSeparable (columnMeasure S n) := by
  have : MeasurableSpace.CountablyGenerated (ColumnIndex n) := inferInstance
  have : SFinite (columnMeasure S n) := inferInstance
  exact inferInstance

/-- The column space is separable. -/
instance columnSpace_separableSpace (S : Lattice) (n : ℕ) :
    TopologicalSpace.SeparableSpace (ColumnSpace S n) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

namespace GroundCell

/-- A weighted sum of finite terms over the levels is finite. -/
theorem tsum_weight_lt_top (E : GroundCell M l hl) {g : ℕ → ℝ≥0∞} (hg : ∀ k, g k < ∞) :
    ∑' k, ENNReal.ofReal (E.weight k) * g k < ∞ := by
  classical
  rw [tsum_eq_sum (s := E.weight_support_finite.toFinset) fun k hk => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hk
    simp [hk]]
  exact ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg k)

section Columns

variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l
local notation "NN" => M.q * l ^ 3

/-- Entries of the column of a family `h_k` of `N`-electron vectors:
`√(w_k N) · h_k((x, σ), q)` at index `(k, σ, q)`. -/
def levelColumnFun (h : ℕ → SpaceSpinL2 S NN) (x : Cell) (p : ColumnIndex n) : ℂ :=
  (Real.sqrt (E.weight p.1 * (NN : ℕ)) : ℂ) * h p.1 (tagJoin hN ((x, p.2.1), p.2.2))

/-- The `ColumnSpace`-valued column of a family of `N`-electron vectors. -/
def levelColumn (h : ℕ → SpaceSpinL2 S NN) : Cell → ColumnSpace S n :=
  curryL2 _ (E.levelColumnFun h)

/-- The column of the ground state is the one made from its eigenfunctions. -/
theorem column_eq_levelColumn : E.column = E.levelColumn E.cell.ψ := rfl

theorem levelColumnFun_stronglyMeasurable (h : ℕ → SpaceSpinL2 S NN) :
    StronglyMeasurable (uncurry (E.levelColumnFun h)) := by
  apply Measurable.stronglyMeasurable
  have hk (k : ℕ) : Measurable fun w : (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
      (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) * h k (tagJoin hN w) :=
    ((Lp.stronglyMeasurable (h k)).measurable.comp (tagJoin hN).measurable).const_mul _
  have hG : Measurable fun z : ℕ × ((Cell × Fin 2) × (Fin n → Cell × Fin 2)) =>
      (Real.sqrt (E.weight z.1 * (NN : ℕ)) : ℂ) * h z.1 (tagJoin hN z.2) :=
    measurable_from_prod_countable_right hk
  have hr : Measurable fun p : Cell × ColumnIndex n =>
      ((p.2.1, ((p.1, p.2.2.1), p.2.2.2)) :
        ℕ × ((Cell × Fin 2) × (Fin n → Cell × Fin 2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact hG.comp hr

theorem eNorm_sq_entry (k : ℕ) (z : ℂ) :
    ‖(Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) * z‖ₑ ^ 2 =
      ENNReal.ofReal (E.weight k) * (NN : ℕ) * ‖z‖ₑ ^ 2 := by
  rw [eNorm_mul, mul_pow, ← ofReal_norm (Complex.ofReal _),
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (E.weight_nonneg _), ENNReal.ofReal_natCast]

/-- Slice integrals of an `N`-electron function: tag position, then tag spin and spectators. -/
theorem lintegral_slices {G : (Fin NN → Cell × Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, ∫⁻ z, G (tagJoin hN ((x, z.1), z.2)) ∂(Measure.count.prod (fermionConfigMeasure S n))
        ∂cellMeasure S = ∫⁻ c, G c ∂fermionConfigMeasure S NN := by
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

/-- **Column norm.** The squared `L²(cellMeasure S; ColumnSpace)` integrand of a level column
integrates to `∑ₖ w_k N ∫ |h_k|²`. -/
theorem lintegral_levelColumnFun (h : ℕ → SpaceSpinL2 S NN) :
    ∫⁻ p, ‖uncurry (E.levelColumnFun h) p‖ₑ ^ 2 ∂((cellMeasure S).prod (columnMeasure S n)) =
      ∑' k, ENNReal.ofReal (E.weight k) * (NN : ℕ) *
        ∫⁻ c, ‖h k c‖ₑ ^ 2 ∂fermionConfigMeasure S NN := by
  have hmeas := (E.levelColumnFun_stronglyMeasurable h).measurable.eNorm.pow_const 2
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hψ (k : ℕ) : Measurable fun c => ‖h k c‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable (h k)).measurable.eNorm.pow_const 2
  have hz (k : ℕ) : Measurable fun p : Cell × (Fin 2 × (Fin n → Cell × Fin 2)) =>
      ‖h k (tagJoin hN ((p.1, p.2.1), p.2.2))‖ₑ ^ 2 :=
    (hψ k).comp ((tagJoin hN).measurable.comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hin (x : Cell) : ∫⁻ p, ‖uncurry (E.levelColumnFun h) (x, p)‖ₑ ^ 2 ∂columnMeasure S n =
      ∑' k, ENNReal.ofReal (E.weight k) * (NN : ℕ) *
        ∫⁻ z, ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2
          ∂(Measure.count.prod (fermionConfigMeasure S n)) := by
    have hm : Measurable fun p : ColumnIndex n => ‖uncurry (E.levelColumnFun h) (x, p)‖ₑ ^ 2 :=
      hmeas.comp measurable_prodMk_left
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
    refine tsum_congr fun k => ?_
    have hzx : Measurable fun z : Fin 2 × (Fin n → Cell × Fin 2) =>
        ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2 :=
      (hψ k).comp ((tagJoin hN).measurable.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    have hpt (z : Fin 2 × (Fin n → Cell × Fin 2)) :
        ‖uncurry (E.levelColumnFun h) (x, (k, z))‖ₑ ^ 2 = ENNReal.ofReal (E.weight k) *
          (NN : ℕ) * ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2 := E.eNorm_sq_entry k _
    rw [lintegral_congr hpt, lintegral_const_mul _ hzx]
  simp_rw [hin]
  rw [lintegral_tsum fun k => (((hz k).lintegral_prod_right').const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ (hz k).lintegral_prod_right', lintegral_slices (hψ k)]

/-- The column of a family with finite weighted mass is square integrable. -/
theorem levelColumn_memLp (h : ℕ → SpaceSpinL2 S NN) :
    MemLp (E.levelColumn h) 2 (cellMeasure S) := by
  refine memLp_curryL2 (E.levelColumnFun_stronglyMeasurable h) ?_
  rw [E.lintegral_levelColumnFun h]
  simp_rw [mul_assoc]
  exact E.tsum_weight_lt_top fun k =>
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lintegral_enorm_sq_Lp_lt_top (h k))

/-- The entries of a column are square-integrable in all variables. -/
theorem levelColumnFun_lintegral_lt_top (h : ℕ → SpaceSpinL2 S NN) :
    ∫⁻ p, ‖uncurry (E.levelColumnFun h) p‖ₑ ^ 2 ∂((cellMeasure S).prod (columnMeasure S n)) < ∞ := by
  rw [E.lintegral_levelColumnFun h]
  simp_rw [mul_assoc]
  exact E.tsum_weight_lt_top fun k =>
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lintegral_enorm_sq_Lp_lt_top (h k))

/-- **Column norm identity.** `∫⁻ ‖levelColumn h x‖² = N ∑ₖ w_k ‖h_k‖²`. -/
theorem lintegral_levelColumn (h : ℕ → SpaceSpinL2 S NN) :
    ∫⁻ x, ‖E.levelColumn h x‖ₑ ^ 2 ∂cellMeasure S =
      (NN : ℕ) * ∑' k, ENNReal.ofReal (E.weight k) * ENNReal.ofReal (‖h k‖ ^ 2) := by
  rw [levelColumn, lintegral_eNorm_sq_curryL2 (E.levelColumnFun_stronglyMeasurable h)
    (E.levelColumnFun_lintegral_lt_top h), E.lintegral_levelColumnFun h,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [lintegral_enorm_sq_Lp]
  ring

/-! ## The column graph equation -/

/-- The column of `-½Δ` in the tag coordinate. -/
def tagKinColumn : Cell → ColumnSpace S n :=
  E.levelColumn fun k => tagKinOp S (tagIndex hN) (E.cell.ψ k)

/-- The column of the spectator kinetic operator. -/
def restKinColumn : Cell → ColumnSpace S n :=
  E.levelColumn fun k => restKinOp S (tagIndex hN) (E.cell.ψ k)

/-- The entries of `V_x F`: the Coulomb energy with the tag at `x` times the entry of `F`. -/
def potentialColumnFun (x : Cell) (p : ColumnIndex n) : ℂ :=
  (Real.sqrt (E.weight p.1 * (NN : ℕ)) : ℂ) *
    ((coulomb M l hl E.cell.green (tagJoin hN ((x, p.2.1), p.2.2)) : ℂ) *
      E.cell.ψ p.1 (tagJoin hN ((x, p.2.1), p.2.2)))

/-- The column of `V_x F`. -/
def potentialColumn : Cell → ColumnSpace S n :=
  curryL2 _ E.potentialColumnFun

/-- **Column graph equation.** For almost every tag position `x`, the tagged column of
the ground ensemble satisfies `(-½Δ_x + K_spec + V_x) F(x) = E₀ F(x)` in `ColumnSpace`. -/
theorem column_graph :
    ∀ᵐ x ∂cellMeasure S,
      E.tagKinColumn x + E.restKinColumn x + E.potentialColumn x =
        (E.groundEnergy : ℂ) • E.column x := by
  have hk : ∀ k, ∀ᵐ x ∂cellMeasure S, ∀ᵐ z ∂(Measure.count.prod (fermionConfigMeasure S n)),
      E.levelColumnFun (fun k => tagKinOp S (tagIndex hN) (E.cell.ψ k)) x (k, z) +
        E.levelColumnFun (fun k => restKinOp S (tagIndex hN) (E.cell.ψ k)) x (k, z) +
          E.potentialColumnFun x (k, z) = (E.groundEnergy : ℂ) * E.columnFun x (k, z) := by
    intro k
    by_cases hw : E.weight k = 0
    · exact ae_of_all _ fun x => ae_of_all _ fun z => by
        simp [levelColumnFun, potentialColumnFun, columnFun, hw]
    · have hsplit : ∀ᵐ c ∂fermionConfigMeasure S NN,
          sectorKinOp S (E.cell.ψ k) (E.cell.graph k) c =
            tagKinOp S (tagIndex hN) (E.cell.ψ k) c + restKinOp S (tagIndex hN) (E.cell.ψ k) c := by
        rw [sectorKinOp_split S (tagIndex hN) (E.cell.graph k)]
        exact Lp.coeFn_add _ _
      filter_upwards [E.graph_slice hw, ae_tagSlice S hN hsplit] with x h1 h2
      filter_upwards [h1, h2] with z e1 e2
      simp only [levelColumnFun, potentialColumnFun, columnFun]
      rw [e2] at e1
      linear_combination (Real.sqrt (E.weight k * (NN : ℕ)) : ℂ) * e1
  have hall := ae_all_iff.2 hk
  have hT := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable _)
    (E.levelColumnFun_lintegral_lt_top fun k => tagKinOp S (tagIndex hN) (E.cell.ψ k))
  have hR := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable _)
    (E.levelColumnFun_lintegral_lt_top fun k => restKinOp S (tagIndex hN) (E.cell.ψ k))
  have hC := ae_memLp_slice (E.levelColumnFun_stronglyMeasurable _)
    (E.levelColumnFun_lintegral_lt_top E.cell.ψ)
  filter_upwards [hall, hT, hR, hC] with x hx hTx hRx hCx
  have heq : ∀ᵐ p ∂columnMeasure S n,
      E.levelColumnFun (fun k => tagKinOp S (tagIndex hN) (E.cell.ψ k)) x p +
        E.levelColumnFun (fun k => restKinOp S (tagIndex hN) (E.cell.ψ k)) x p +
          E.potentialColumnFun x p = (E.groundEnergy : ℂ) * E.columnFun x p :=
    ae_columnMeasure (P := fun p =>
      E.levelColumnFun (fun k => tagKinOp S (tagIndex hN) (E.cell.ψ k)) x p +
        E.levelColumnFun (fun k => restKinOp S (tagIndex hN) (E.cell.ψ k)) x p +
          E.potentialColumnFun x p = (E.groundEnergy : ℂ) * E.columnFun x p) hx
  have hV : MemLp (E.potentialColumnFun x) 2 (columnMeasure S n) := by
    refine ((hCx.const_smul (E.groundEnergy : ℂ)).sub (hTx.add hRx)).ae_eq ?_
    filter_upwards [heq] with p hp
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : E.levelColumnFun E.cell.ψ x p = E.columnFun x p := rfl
    rw [this]
    linear_combination -hp
  rw [tagKinColumn, restKinColumn, levelColumn, levelColumn, potentialColumn, column,
    curryL2_of_memLp hTx, curryL2_of_memLp hRx, curryL2_of_memLp hV,
    curryL2_of_memLp (f := E.columnFun) hCx,
    ← MemLp.toLp_add, ← MemLp.toLp_add,
    ← MemLp.toLp_const_smul (E.groundEnergy : ℂ) (f := E.columnFun x) hCx]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [heq] with p hp
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hp

/-! ## The column gradient -/

/-- The derivative `∂_a F` of the column in the position of the tag. -/
def columnGrad (a : Fin 3) : Cell → ColumnSpace S n :=
  E.levelColumn fun k => hardySectorGradient S (E.cell.ψ k) (tagIndex hN) a

/-- The gradient of the column is square-integrable. -/
theorem columnGrad_memLp (a : Fin 3) : MemLp (E.columnGrad a) 2 (cellMeasure S) :=
  E.levelColumn_memLp _

theorem columnGrad_stronglyMeasurable (a : Fin 3) : StronglyMeasurable (E.columnGrad a) :=
  stronglyMeasurable_curryL2 (E.levelColumnFun_stronglyMeasurable _)

/-- The kinetic energy of the tag in the eigenfunction `ψ_k`. -/
def levelTagKinetic (k : ℕ) : ℝ := (inner ℂ (E.cell.ψ k) (tagKinOp S (tagIndex hN) (E.cell.ψ k))).re

/-- **Column gradient energy.** `∫ T = ∫ ∑ₐ ‖∂_a F‖² = N ∑ₖ w_k · 2 (tag kinetic energy)`. -/
theorem lintegral_columnGrad :
    ∫⁻ x, ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2 ∂cellMeasure S =
      (NN : ℕ) * ∑' k, ENNReal.ofReal (E.weight k) * ENNReal.ofReal (2 * E.levelTagKinetic k) := by
  rw [lintegral_finsetSum _ fun a _ => (E.columnGrad_stronglyMeasurable a).eNorm.pow_const 2]
  simp_rw [columnGrad, lintegral_levelColumn]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun a _ => CompleteLattice.summable)]
  congr 1
  refine tsum_congr fun k => ?_
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg _,
    tagGradient_normSq S (tagIndex hN) (E.cell.graph k), levelTagKinetic]

end Columns

end GroundCell

end ThermalCrystals.Ground
