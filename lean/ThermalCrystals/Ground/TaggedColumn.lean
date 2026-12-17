import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.Ground.TaggedCurry

/-!
# The Hilbert-valued tagged column of a physical ground ensemble

The ground density is `n(x) = ‖F(x)‖²` for the physical tagged column with the original
ensemble weights. This file
defines that column on the actual `GroundCell` objects and proves the identities every later
contact step uses.

* `tagJoin hN` reinserts a tag `(x, σ)` in front of `n` spectators, read as an `N`-electron
  configuration (`N = n + 1`). It is a measure-preserving measurable equivalence
  (`measurePreserving_tagJoin`).
* `GroundCell.column E x` lies in `ColumnSpace S n = L²(ℕ × Fin 2 × Cfg n)` (ensemble level,
  tag spin, spectators). Its entries are `√(w_k N) · ψ_k((x, σ), q)`.
* `GroundCell.column_stronglyMeasurable`, `GroundCell.column_memLp`: the column is a Bochner
  square-integrable `ColumnSpace`-valued function on the supercell.
* `GroundCell.lintegral_column`: `∫⁻ g(x) ‖F x‖² = N ∫⁻ g(x_tag) dP` against the joint law.
  With `g = 1`, `∫⁻ ‖F‖² = N` (`GroundCell.lintegral_column_one`).
* `GroundCell.lintegral_tag_eq`: every tag has the same marginal (antisymmetry).
* `GroundCell.primitiveMeasure_eq_fold`: the primitive density measure is the folded column
  density `(l³)⁻¹ · (l •)_* (‖F‖² · cellMeasure S)`. Hence `IsDensity u` says exactly that the
  continuous `u` represents the folded `‖F‖²` (`GroundCell.isDensity_iff_fold`,
  `GroundCell.IsDensity.lintegral_fold`).
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## Splitting off one tag -/

section Split

variable {N n : ℕ}

/-- Reinsert a tag `(x, σ)` in front of `n` spectators, read as an `N`-electron configuration. -/
def tagJoin (hN : N = n + 1) :
    ((Cell × Fin 2) × (Fin n → Cell × Fin 2)) ≃ᵐ (Fin N → Cell × Fin 2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Cell × Fin 2) 0).symm.trans
    (MeasurableEquiv.arrowCongr' (finCongr hN.symm) (MeasurableEquiv.refl _))

/-- The tagged slot of an `N`-electron configuration. -/
def tagSlot (hN : N = n + 1) : Fin N := Fin.cast hN.symm 0

theorem tagJoin_apply (hN : N = n + 1) (p : (Cell × Fin 2) × (Fin n → Cell × Fin 2))
    (i : Fin N) :
    tagJoin hN p i = (Fin.cons p.1 p.2 : Fin (n + 1) → Cell × Fin 2) (Fin.cast hN i) := by
  simp [tagJoin, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr,
    MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem tagJoin_tagSlot (hN : N = n + 1) (p : (Cell × Fin 2) × (Fin n → Cell × Fin 2)) :
    tagJoin hN p (tagSlot hN) = p.1 := by
  simp [tagJoin_apply, tagSlot]

theorem measurePreserving_tagJoin (S : Lattice) (hN : N = n + 1) :
    MeasurePreserving (tagJoin hN) ((spaceSpinMeasure S).prod (fermionConfigMeasure S n))
      (fermionConfigMeasure S N) := by
  have h₁ := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0)
  have h₂ := measurePreserving_arrowCongr' (fun _ : Fin (n + 1) => spaceSpinMeasure S)
    (fun _ : Fin N => spaceSpinMeasure S) (finCongr hN.symm) (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id _)
  rw [tagJoin, MeasurableEquiv.coe_trans]
  exact h₂.comp h₁

end Split

/-! ## Antisymmetry gives equal tag marginals -/

/-- For an antisymmetric vector, `|ψ|²` is permutation invariant under the configuration law. -/
theorem lintegral_perm_of_fermion {S : Lattice} {N : ℕ} {ψ : SpaceSpinL2 S N}
    (hψ : ψ ∈ FermionSpace S N) (σ : Equiv.Perm (Fin N)) {G : (Fin N → Cell × Fin 2) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ c, ENNReal.ofReal (‖ψ c‖ ^ 2) * G (c ∘ σ) ∂fermionConfigMeasure S N =
      ∫⁻ c, ENNReal.ofReal (‖ψ c‖ ^ 2) * G c ∂fermionConfigMeasure S N := by
  have hP : MeasurePreserving (fun c : Fin N → Cell × Fin 2 => c ∘ σ)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have hH : Measurable fun c => ENNReal.ofReal (‖ψ c‖ ^ 2) * G c :=
    (ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2)).mul hG
  rw [← hP.lintegral_comp hH]
  refine lintegral_congr_ae ?_
  have hsign := (mem_fermionSpace ψ).1 hψ σ
  filter_upwards [fermionPerm_apply_ae σ ψ, Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) ψ]
    with c h₁ h₂
  rw [hsign] at h₁
  have hc : ‖ψ (c ∘ σ)‖ = ‖ψ c‖ := by
    rw [← h₁, h₂, Pi.smul_apply, smul_eq_mul, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [hc]

/-! ## Spectator count and the column space -/

variable {Λ : Lattice}

/-- The number of spectators: every electron but the tagged one. -/
def spectators (M : NeutralMotif Λ) (l : ℕ) : ℕ := M.q * l ^ 3 - 1

theorem particles_succ (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) :
    M.q * l ^ 3 = spectators M l + 1 := by
  have : 0 < M.q * l ^ 3 := Nat.mul_pos M.q_pos (pow_pos (by omega) 3)
  unfold spectators
  omega

/-- Index of a column entry: ensemble level, tag spin and spectator configuration. -/
abbrev ColumnIndex (n : ℕ) := ℕ × (Fin 2 × (Fin n → Cell × Fin 2))

/-- Counting measure on levels and tag spins, physical product measure on spectators. -/
abbrev columnMeasure (S : Lattice) (n : ℕ) : Measure (ColumnIndex n) :=
  (Measure.count : Measure ℕ).prod
    ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))

/-- The Hilbert space of one column value: weighted ensemble levels, tag spin, spectators. -/
abbrev ColumnSpace (S : Lattice) (n : ℕ) := Lp ℂ 2 (columnMeasure S n)

namespace GroundCell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

theorem member_fermion (E : GroundCell M l hl) (k : ℕ) :
    E.cell.ψ k ∈ FermionSpace (Λ.supercell l hl) (M.q * l ^ 3) := by
  have h := E.cell.member k
  rw [E.unrestricted] at h
  exact h

/-- The joint law as a weighted sum of `|ψ_k|²` integrals. -/
theorem lintegral_configurationLaw (E : GroundCell M l hl)
    {G : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ c, G c ∂E.configurationLaw = ∑' k, ENNReal.ofReal (E.weight k) *
      ∫⁻ c, ENNReal.ofReal (‖E.cell.ψ k c‖ ^ 2) * G c
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  rw [configurationLaw, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  have hd : Measurable fun c => ENNReal.ofReal (‖E.cell.ψ k c‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.norm.pow_const 2)
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hd hG, smul_eq_mul]
  rfl

/-- Every tag has the same marginal under the ground ensemble law. -/
theorem lintegral_tag_eq (E : GroundCell M l hl) {g : Cell × Fin 2 → ℝ≥0∞}
    (hg : Measurable g) (i j : Fin (M.q * l ^ 3)) :
    ∫⁻ c, g (c i) ∂E.configurationLaw = ∫⁻ c, g (c j) ∂E.configurationLaw := by
  have hi : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 => g (c i) :=
    hg.comp (measurable_pi_apply i)
  have hj : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 => g (c j) :=
    hg.comp (measurable_pi_apply j)
  rw [lintegral_configurationLaw E hi, lintegral_configurationLaw E hj]
  refine tsum_congr fun k => ?_
  congr 1
  have h := lintegral_perm_of_fermion (E.member_fermion k) (Equiv.swap i j)
    (hg.comp (measurable_pi_apply j))
  simpa [Function.comp_apply, Equiv.swap_apply_right] using h

/-! ## The column -/

/-- Entries of the tagged column at tag position `x`:
`√(w_k N) · ψ_k((x, σ), q)` at index `(k, σ, q)`. The tag is slot `0`. -/
def columnFun (E : GroundCell M l hl) (x : Cell) (p : ColumnIndex (spectators M l)) : ℂ :=
  (Real.sqrt (E.weight p.1 * (M.q * l ^ 3 : ℕ)) : ℂ) *
    E.cell.ψ p.1 (tagJoin (particles_succ M hl) ((x, p.2.1), p.2.2))

/-- The Hilbert-valued tagged column `F(x) = √N ψ(x, ·)` of the ground ensemble, with the
ensemble weights carried by the level index. -/
def column (E : GroundCell M l hl) : Cell → ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  curryL2 _ E.columnFun

theorem columnFun_stronglyMeasurable (E : GroundCell M l hl) :
    StronglyMeasurable (uncurry E.columnFun) := by
  apply Measurable.stronglyMeasurable
  have hk (k : ℕ) : Measurable fun w : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) =>
      E.cell.ψ k (tagJoin (particles_succ M hl) w) :=
    (Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp (tagJoin (particles_succ M hl)).measurable
  have hk2 (k : ℕ) : Measurable fun w : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) =>
      (Real.sqrt (E.weight k * (M.q * l ^ 3 : ℕ)) : ℂ) *
        E.cell.ψ k (tagJoin (particles_succ M hl) w) :=
    (hk k).const_mul _
  have hG : Measurable fun z : ℕ × ((Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2)) =>
      (Real.sqrt (E.weight z.1 * (M.q * l ^ 3 : ℕ)) : ℂ) *
        E.cell.ψ z.1 (tagJoin (particles_succ M hl) z.2) :=
    measurable_from_prod_countable_right hk2
  have hr : Measurable fun p : Cell × ColumnIndex (spectators M l) =>
      ((p.2.1, ((p.1, p.2.2.1), p.2.2.2)) :
        ℕ × ((Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact hG.comp hr

theorem column_stronglyMeasurable (E : GroundCell M l hl) : StronglyMeasurable E.column :=
  stronglyMeasurable_curryL2 E.columnFun_stronglyMeasurable

private theorem eNorm_sq_columnFun (E : GroundCell M l hl) (x : Cell)
    (p : ColumnIndex (spectators M l)) :
    ‖E.columnFun x p‖ₑ ^ 2 = ENNReal.ofReal (E.weight p.1) * (M.q * l ^ 3 : ℕ) *
      ‖E.cell.ψ p.1 (tagJoin (particles_succ M hl) ((x, p.2.1), p.2.2))‖ₑ ^ 2 := by
  rw [columnFun, eNorm_mul, mul_pow, ← ofReal_norm (Complex.ofReal _),
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (E.weight_nonneg _), ENNReal.ofReal_natCast]

section ColumnLaw

variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l

private theorem meas_psi (k : ℕ) : Measurable fun c => ‖E.cell.ψ k c‖ₑ ^ 2 :=
  (Lp.stronglyMeasurable (E.cell.ψ k)).measurable.eNorm.pow_const 2

private theorem meas_slice (k : ℕ) :
    Measurable fun w : (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
      ‖E.cell.ψ k (tagJoin hN w)‖ₑ ^ 2 :=
  (meas_psi E k).comp (tagJoin hN).measurable

private theorem meas_xz (k : ℕ) :
    Measurable fun p : Cell × (Fin 2 × (Fin n → Cell × Fin 2)) =>
      ‖E.cell.ψ k (tagJoin hN ((p.1, p.2.1), p.2.2))‖ₑ ^ 2 :=
  (meas_slice E k).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

private theorem meas_z (k : ℕ) (x : Cell) :
    Measurable fun z : Fin 2 × (Fin n → Cell × Fin 2) =>
      ‖E.cell.ψ k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2 :=
  (meas_slice E k).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private theorem meas_q (k : ℕ) (x : Cell) (σ : Fin 2) :
    Measurable fun q : Fin n → Cell × Fin 2 => ‖E.cell.ψ k (tagJoin hN ((x, σ), q))‖ₑ ^ 2 :=
  (meas_slice E k).comp measurable_prodMk_left

/-- The level-`k` slice mass at tag position `x`. -/
private def sliceMass (k : ℕ) (x : Cell) : ℝ≥0∞ :=
  ∫⁻ z : Fin 2 × (Fin n → Cell × Fin 2), ‖E.cell.ψ k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2
    ∂(Measure.count.prod (fermionConfigMeasure S n))

private theorem meas_sliceMass (k : ℕ) : Measurable (sliceMass E k) :=
  (meas_xz E k).lintegral_prod_right'

private theorem inner_columnFun (x : Cell) :
    ∫⁻ p, ‖E.columnFun x p‖ₑ ^ 2 ∂columnMeasure S n =
      ∑' k, ENNReal.ofReal (E.weight k) * (M.q * l ^ 3 : ℕ) * sliceMass E k x := by
  have hm : Measurable fun p : ColumnIndex n => ‖E.columnFun x p‖ₑ ^ 2 :=
    (E.columnFun_stronglyMeasurable.measurable.comp measurable_prodMk_left).eNorm.pow_const 2
  rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
  refine tsum_congr fun k => ?_
  have hpt (z : Fin 2 × (Fin n → Cell × Fin 2)) : ‖E.columnFun x (k, z)‖ₑ ^ 2 =
      ENNReal.ofReal (E.weight k) * (M.q * l ^ 3 : ℕ) *
        ‖E.cell.ψ k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2 := eNorm_sq_columnFun E x (k, z)
  rw [lintegral_congr hpt, lintegral_const_mul _ (meas_z E k x)]
  rfl

private theorem comb_slice (k : ℕ) {g : Cell → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x * sliceMass E k x ∂cellMeasure S =
      ∫⁻ c, g (c (tagSlot hN)).1 * ‖E.cell.ψ k c‖ₑ ^ 2 ∂fermionConfigMeasure S (M.q * l ^ 3) := by
  have hmp := measurePreserving_tagJoin S hN
  have hG : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      g (c (tagSlot hN)).1 * ‖E.cell.ψ k c‖ₑ ^ 2 :=
    (hg.comp (measurable_fst.comp (measurable_pi_apply _))).mul (meas_psi E k)
  rw [← hmp.lintegral_comp hG]
  have hw : Measurable fun w : (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
      g w.1.1 * ‖E.cell.ψ k (tagJoin hN w)‖ₑ ^ 2 :=
    (hg.comp (measurable_fst.comp measurable_fst)).mul (meas_slice E k)
  have hcongr : ∀ w : (Cell × Fin 2) × (Fin n → Cell × Fin 2),
      g ((tagJoin hN w) (tagSlot hN)).1 * ‖E.cell.ψ k (tagJoin hN w)‖ₑ ^ 2 =
        g w.1.1 * ‖E.cell.ψ k (tagJoin hN w)‖ₑ ^ 2 := fun w => by
    rw [tagJoin_tagSlot]
  rw [lintegral_congr hcongr]
  have ht : Measurable fun t : Cell × Fin 2 =>
      ∫⁻ q, g t.1 * ‖E.cell.ψ k (tagJoin hN (t, q))‖ₑ ^ 2 ∂fermionConfigMeasure S n :=
    hw.lintegral_prod_right'
  rw [lintegral_prod _ hw.aemeasurable, lintegral_prod _ ht.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hσ : Measurable fun σ : Fin 2 =>
      ∫⁻ q, ‖E.cell.ψ k (tagJoin hN ((x, σ), q))‖ₑ ^ 2 ∂fermionConfigMeasure S n :=
    (meas_z E k x).lintegral_prod_right'
  rw [sliceMass, lintegral_prod _ (meas_z E k x).aemeasurable, ← lintegral_const_mul _ hσ]
  refine lintegral_congr fun σ => ?_
  rw [← lintegral_const_mul _ (meas_q E k x σ)]

/-- The column density against any nonnegative tag weight equals `N` times the tagged
marginal of the ground ensemble law (before the a.e. identification with `‖F x‖²`). -/
theorem lintegral_columnFun {g : Cell → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x * ∫⁻ p, ‖E.columnFun x p‖ₑ ^ 2 ∂columnMeasure S n ∂cellMeasure S =
      (M.q * l ^ 3 : ℕ) * ∫⁻ c, g (c (tagSlot hN)).1 ∂E.configurationLaw := by
  have hgs : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 => g (c (tagSlot hN)).1 :=
    hg.comp (measurable_fst.comp (measurable_pi_apply _))
  have hL (x : Cell) : g x * ∫⁻ p, ‖E.columnFun x p‖ₑ ^ 2 ∂columnMeasure S n =
      ∑' k, ENNReal.ofReal (E.weight k) * (M.q * l ^ 3 : ℕ) * (g x * sliceMass E k x) := by
    rw [inner_columnFun, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  have hmk (k : ℕ) : Measurable fun x => g x * sliceMass E k x := hg.mul (meas_sliceMass E k)
  have hmk' (k : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (E.weight k) *
      (M.q * l ^ 3 : ℕ) * (g x * sliceMass E k x)) (cellMeasure S) :=
    ((hmk k).const_mul _).aemeasurable
  rw [lintegral_congr hL, lintegral_tsum hmk', lintegral_configurationLaw E hgs,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ (hmk k), comb_slice E k hg]
  have hc (c : Fin (M.q * l ^ 3) → Cell × Fin 2) :
      ENNReal.ofReal (‖E.cell.ψ k c‖ ^ 2) * g (c (tagSlot hN)).1 =
        g (c (tagSlot hN)).1 * ‖E.cell.ψ k c‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
  rw [lintegral_congr hc]
  ring

end ColumnLaw

/-- The total column mass is the electron number. -/
theorem lintegral_columnFun_total (E : GroundCell M l hl) :
    ∫⁻ p, ‖uncurry E.columnFun p‖ₑ ^ 2
        ∂((cellMeasure (Λ.supercell l hl)).prod (columnMeasure (Λ.supercell l hl) (spectators M l))) =
      (M.q * l ^ 3 : ℕ) := by
  rw [lintegral_prod _ (E.columnFun_stronglyMeasurable.measurable.eNorm.pow_const 2).aemeasurable]
  have h := E.lintegral_columnFun (g := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
  exact h

theorem column_memLp (E : GroundCell M l hl) :
    MemLp E.column 2 (cellMeasure (Λ.supercell l hl)) :=
  memLp_curryL2 E.columnFun_stronglyMeasurable
    (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)

theorem ae_eNorm_sq_column (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), ‖E.column x‖ₑ ^ 2 =
      ∫⁻ p, ‖E.columnFun x p‖ₑ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) :=
  ae_eNorm_sq_curryL2 E.columnFun_stronglyMeasurable
    (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)

/-- **Column law.** `∫⁻ g(x) ‖F x‖² d(cellMeasure S) = N ∫⁻ g(x_tag) dP_Γ`. -/
theorem lintegral_column (E : GroundCell M l hl) {g : Cell → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x * ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) =
      (M.q * l ^ 3 : ℕ) * ∫⁻ c, g (c (tagSlot (particles_succ M hl))).1 ∂E.configurationLaw := by
  rw [← E.lintegral_columnFun hg]
  exact lintegral_congr_ae (E.ae_eNorm_sq_column.mono fun x hx => by simp only [hx])

/-- The column density integrates to the electron number over the supercell. -/
theorem lintegral_column_one (E : GroundCell M l hl) :
    ∫⁻ x, ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) = (M.q * l ^ 3 : ℕ) := by
  have h := E.lintegral_column (g := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
  exact h

/-! ## The primitive density is the folded column density -/

/-- The folded column density measure on the primitive cell. -/
def foldMeasure (E : GroundCell M l hl) : Measure Cell :=
  ENNReal.ofReal ((l : ℝ) ^ 3)⁻¹ • Measure.map (fun x : Cell => l • x)
    ((cellMeasure (Λ.supercell l hl)).withDensity fun x => ‖E.column x‖ₑ ^ 2)

private theorem measurable_nsmul_cell (l : ℕ) : Measurable fun x : Cell => l • x :=
  (continuous_nsmul l).measurable

/-- **Fold identity.** The primitive density measure of a ground ensemble is the folded
squared norm of its tagged column. -/
theorem primitiveMeasure_eq_fold (E : GroundCell M l hl) : E.primitiveMeasure = E.foldMeasure := by
  rw [primitiveMeasure, foldMeasure]
  congr 1
  ext s hs
  have hT := measurable_nsmul_cell l
  set hN := particles_succ M hl
  have hgi : Measurable fun t : Cell × Fin 2 => s.indicator (1 : Cell → ℝ≥0∞) (l • t.1) :=
    (measurable_one.indicator hs).comp (hT.comp measurable_fst)
  have hterm (i : Fin (M.q * l ^ 3)) :
      Measure.map (fun x : Fin (M.q * l ^ 3) → Cell × Fin 2 => l • (x i).1) E.configurationLaw s =
        ∫⁻ c, s.indicator 1 (l • (c (tagSlot hN)).1) ∂E.configurationLaw := by
    have hmi : Measurable fun x : Fin (M.q * l ^ 3) → Cell × Fin 2 => l • (x i).1 :=
      hT.comp (measurable_fst.comp (measurable_pi_apply i))
    rw [Measure.map_apply hmi hs, ← lintegral_indicator_one (hmi hs)]
    refine Eq.trans (lintegral_congr fun c => ?_) (E.lintegral_tag_eq hgi i (tagSlot hN))
    by_cases hc : l • (c i).1 ∈ s <;> simp [hc, Set.indicator]
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Measure.map_apply hT hs, withDensity_apply _ (hT hs),
    ← lintegral_indicator (hT hs)]
  have hgc : Measurable fun x : Cell => s.indicator (1 : Cell → ℝ≥0∞) (l • x) :=
    (measurable_one.indicator hs).comp hT
  rw [← E.lintegral_column hgc]
  refine lintegral_congr fun x => ?_
  by_cases hx : l • x ∈ s <;> simp [hx, Set.indicator]

/-- `IsDensity u` says exactly that the continuous `u` represents the folded column density. -/
theorem isDensity_iff_fold (E : GroundCell M l hl) (u : Cell → ℝ) :
    E.IsDensity u ↔ Continuous u ∧ (∀ x, 0 ≤ u x) ∧ E.foldMeasure = physDensityMeasure Λ u := by
  rw [IsDensity, primitiveMeasure_eq_fold]

/-- The weak form of `u = folded ‖F‖²`: for every nonnegative measurable primitive test `g`,
`∫⁻ g · (Λ.vol u) dμcell = (l³)⁻¹ ∫⁻ g(l • x) ‖F x‖² d(cellMeasure S)`. -/
theorem IsDensity.lintegral_fold {E : GroundCell M l hl} {u : Cell → ℝ} (h : E.IsDensity u)
    {g : Cell → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ, ENNReal.ofReal (Λ.vol * u θ) * g θ ∂μcell =
      ENNReal.ofReal ((l : ℝ) ^ 3)⁻¹ *
        ∫⁻ x, g (l • x) * ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) := by
  have hm := ((E.isDensity_iff_fold u).1 h).2.2
  have hdens : Measurable fun θ => ENNReal.ofReal (Λ.vol * u θ) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul h.1.measurable)
  have hcol : Measurable fun x => ‖E.column x‖ₑ ^ 2 :=
    E.column_stronglyMeasurable.eNorm.pow_const 2
  have hgl : Measurable fun x : Cell => g (l • x) := hg.comp (measurable_nsmul_cell l)
  have h₁ : ∫⁻ θ, g θ ∂physDensityMeasure Λ u =
      ∫⁻ θ, ENNReal.ofReal (Λ.vol * u θ) * g θ ∂μcell :=
    lintegral_withDensity_eq_lintegral_mul _ hdens hg
  rw [← h₁, ← hm, foldMeasure, lintegral_smul_measure,
    lintegral_map hg (measurable_nsmul_cell l),
    lintegral_withDensity_eq_lintegral_mul _ hcol hgl]
  simp only [Pi.mul_apply, mul_comm (‖_‖ₑ ^ 2), smul_eq_mul]

end GroundCell

end ThermalCrystals.Ground
