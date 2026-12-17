import ThermalCrystals.Ground.TwoColumn
import ThermalCrystals.Ground.ColumnGraph

/-!
# The two-tag graph equation

The two-tag equation `(-½Δ_x - ½Δ_y + K_spec + U(x, y; ·) - E₀) F₂ = 0` for the
two-annihilation column `F₂ = E.twoColumn hN`. This file proves it on the actual
`GroundCell` objects, mirroring `GroundCell.column_graph` (S0.4).

* `twoTagJoin_first`, `twoTagJoin_second`: the two tags sit in the slots `tagSlotFirst hN`
  (`0`) and `tagSlotSecond hN` (`1`) of the `N`-electron configuration.
* `twoRestKinOp S i j`: the kinetic operator of every electron but `i` and `j`, defined as
  `restKinOp S i - tagKinOp S j`, and
  `sectorKinOp = tagKinOp i + tagKinOp j + twoRestKinOp i j` (`sectorKinOp_split_two`).
* `GroundCell.twoLevelColumn E hN h`: the two-tag column of any family `h_k` of `N`-electron
  vectors; `E.twoColumn hN = E.twoLevelColumn hN E.cell.ψ`. It is square integrable on the
  product cell (`twoLevelColumn_memLp`).
* **S0.8 (In-eq)** `GroundCell.twoColumn_graph`: for almost every `(x, y)`, in
  `ColumnSpace' S (N - 2)`,
  `tagKin₁ F₂ + tagKin₂ F₂ + restKin F₂ + potential F₂ = E₀ • F₂`, with `tagKin₁`/`tagKin₂` the
  columns of `-½Δ` in the first/second tag, `restKin` the column of the kinetic operator of the
  `N - 2` spectators, and `potential` the column of the actual conducting-Ewald `coulomb` with
  both tags inserted by `twoTagJoin`.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## Tag slots and the two-tag rest kinetic operator -/

section Slots

variable {N n : ℕ}

/-- The slot of the first tag. -/
def tagSlotFirst (hN : N = n + 2) : Fin N := ⟨0, by omega⟩

/-- The slot of the second tag. -/
def tagSlotSecond (hN : N = n + 2) : Fin N := ⟨1, by omega⟩

theorem tagSlotFirst_ne_second (hN : N = n + 2) : tagSlotFirst hN ≠ tagSlotSecond hN := by
  simp [tagSlotFirst, tagSlotSecond, Fin.ext_iff]

theorem twoTagJoin_first (hN : N = n + 2)
    (w : ((Cell × Fin 2) × (Cell × Fin 2)) × (Fin n → Cell × Fin 2)) :
    twoTagJoin hN w (tagSlotFirst hN) = w.1.1 := by
  have hN' : N = (n + 1) + 1 := by omega
  simp only [twoTagJoin, MeasurableEquiv.coe_trans, Function.comp_apply, tagJoin_apply]
  have h0 : Fin.cast hN' (tagSlotFirst hN) = 0 := by ext; simp [tagSlotFirst]
  rw [h0, Fin.cons_zero]
  rfl

theorem twoTagJoin_second (hN : N = n + 2)
    (w : ((Cell × Fin 2) × (Cell × Fin 2)) × (Fin n → Cell × Fin 2)) :
    twoTagJoin hN w (tagSlotSecond hN) = w.1.2 := by
  have hN' : N = (n + 1) + 1 := by omega
  simp only [twoTagJoin, MeasurableEquiv.coe_trans, Function.comp_apply, tagJoin_apply]
  have h1 : Fin.cast hN' (tagSlotSecond hN) = Fin.succ 0 := by
    ext; simp [tagSlotSecond]
  rw [h1, Fin.cons_succ]
  rfl

end Slots

section RestKin

variable {N : ℕ} (S : Lattice)

/-- The kinetic operator of all electrons other than `i` and `j`. -/
def twoRestKinOp (i j : Fin N) (f : SpaceSpinL2 S N) : SpaceSpinL2 S N :=
  restKinOp S i f - tagKinOp S j f

/-- **Two-tag kinetic split.** -/
theorem sectorKinOp_split_two (i j : Fin N) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f) :
    sectorKinOp S f hf = tagKinOp S i f + tagKinOp S j f + twoRestKinOp S i j f := by
  rw [sectorKinOp_split S i hf, twoRestKinOp]
  abel

end RestKin

/-! ## Two-tag slices -/

section Slices

variable {N n : ℕ}

/-- Reorder two positions, two spins and spectators into two space-spin tags and spectators. -/
def twoTagArrange (n : ℕ) :
    (Cell × Cell) × (Fin 2 × (Fin 2 × (Fin n → Cell × Fin 2))) ≃ᵐ
      (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin n → Cell × Fin 2)) where
  toFun p := (((p.1.1, p.2.1), (p.1.2, p.2.2.1)), p.2.2.2)
  invFun p := ((p.1.1.1, p.1.2.1), (p.1.1.2, (p.1.2.2, p.2)))
  left_inv p := by rcases p with ⟨⟨x, y⟩, σ, τ, q⟩; rfl
  right_inv p := by rcases p with ⟨⟨⟨x, σ⟩, ⟨y, τ⟩⟩, q⟩; rfl
  measurable_toFun := by
    change Measurable fun p : (Cell × Cell) ×
      (Fin 2 × (Fin 2 × (Fin n → Cell × Fin 2))) =>
        (((p.1.1, p.2.1), (p.1.2, p.2.2.1)), p.2.2.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun p :
      (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin n → Cell × Fin 2)) =>
        ((p.1.1.1, p.1.2.1), (p.1.1.2, (p.1.2.2, p.2)))
    fun_prop

theorem measurePreserving_twoTagArrange (S : Lattice) (n : ℕ) :
    MeasurePreserving (twoTagArrange n)
      (((cellMeasure S).prod (cellMeasure S)).prod
        ((Measure.count : Measure (Fin 2)).prod
          ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))))
      (((spaceSpinMeasure S).prod (spaceSpinMeasure S)).prod (fermionConfigMeasure S n)) := by
  let μ := cellMeasure S
  let c := (Measure.count : Measure (Fin 2))
  let ν := fermionConfigMeasure S n
  have h₁ := measurePreserving_prodAssoc μ μ (c.prod (c.prod ν))
  have h₂ := (MeasurePreserving.id μ).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ c (c.prod ν)))
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := c)).prod (MeasurePreserving.id (c.prod ν)))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc c μ (c.prod ν))
  have h₅ := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ c (μ.prod (c.prod ν)))
  have h₆ := (MeasurePreserving.id (μ.prod c)).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ c ν))
  have h₇ := MeasurePreserving.symm _
    (measurePreserving_prodAssoc (μ.prod c) (μ.prod c) ν)
  have h := h₇.comp (h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))))
  refine ⟨(twoTagArrange n).measurable, ?_⟩
  rw [← h.map_eq]
  congr 1

/-- The joined two-tag configuration map from positions and the fibre index. -/
theorem measurePreserving_twoTagJoin_arrange (S : Lattice) (hN : N = n + 2) :
    MeasurePreserving (fun p => twoTagJoin hN (twoTagArrange n p))
      (((cellMeasure S).prod (cellMeasure S)).prod
        ((Measure.count : Measure (Fin 2)).prod
          ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))))
      (fermionConfigMeasure S N) :=
  (measurePreserving_twoTagJoin S hN).comp (measurePreserving_twoTagArrange S n)

/-- An a.e. statement on `N`-electron configurations holds on almost every two-tag slice. -/
theorem ae_twoTagSlice (S : Lattice) (hN : N = n + 2)
    {P : (Fin N → Cell × Fin 2) → Prop} (h : ∀ᵐ c ∂fermionConfigMeasure S N, P c) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)),
      ∀ᵐ z ∂((Measure.count : Measure (Fin 2)).prod
          ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))),
        P (twoTagJoin hN (twoTagArrange n (xy, z))) :=
  Measure.ae_ae_of_ae_prod
    ((measurePreserving_twoTagJoin_arrange S hN).quasiMeasurePreserving.ae h)

/-- Almost everywhere on the two-tag column index: level by level. -/
theorem ae_columnMeasure' {S : Lattice} {P : ColumnIndex' n → Prop}
    (h : ∀ k, ∀ᵐ z ∂((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))), P (k, z)) :
    ∀ᵐ p ∂columnMeasure' S n, P p := by
  rw [ae_iff]
  have hsub : {p : ColumnIndex' n | ¬ P p} ⊆
      ⋃ k, ({k} : Set ℕ) ×ˢ toMeasurable ((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)))
        {z | ¬ P (k, z)} := by
    rintro ⟨k, z⟩ hp
    exact Set.mem_iUnion.2 ⟨k, Set.mk_mem_prod rfl (subset_toMeasurable _ _ hp)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [Measure.prod_prod, measure_toMeasurable, ae_iff.1 (h k), mul_zero]

end Slices

private theorem lintegral_sq_lt_top' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : ∫⁻ c, ‖g c‖ₑ ^ 2 ∂μ < ∞ :=
  (memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "NN" => M.q * l ^ 3

/-! ## Two-tag level columns -/

/-- Entries of the two-tag column of a family `h_k` of `N`-electron vectors. -/
def twoLevelColumnFun (hN : 2 ≤ NN) (h : ℕ → SpaceSpinL2 S NN) (xy : Cell × Cell)
    (p : ColumnIndex' (NN - 2)) : ℂ :=
  (Real.sqrt (E.weight p.1 * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) *
    h p.1 (twoTagJoin (n := NN - 2) (by omega) (((xy.1, p.2.1), (xy.2, p.2.2.1)), p.2.2.2))

/-- The two-tag column of a family of `N`-electron vectors. -/
def twoLevelColumn (hN : 2 ≤ NN) (h : ℕ → SpaceSpinL2 S NN) :
    Cell × Cell → ColumnSpace' S (NN - 2) :=
  curryL2 _ (E.twoLevelColumnFun hN h)

theorem twoColumn_eq_twoLevelColumn (hN : 2 ≤ NN) :
    E.twoColumn hN = E.twoLevelColumn hN E.cell.ψ := rfl

set_option maxHeartbeats 400000 in
theorem twoLevelColumnFun_stronglyMeasurable (hN : 2 ≤ NN) (h : ℕ → SpaceSpinL2 S NN) :
    StronglyMeasurable (uncurry (E.twoLevelColumnFun hN h)) := by
  apply Measurable.stronglyMeasurable
  have hk (k : ℕ) : Measurable fun w :
      (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin (NN - 2) → Cell × Fin 2)) =>
      (Real.sqrt (E.weight k * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) *
        h k (twoTagJoin (n := NN - 2) (by omega) w) :=
    ((Lp.stronglyMeasurable (h k)).measurable.comp
      (twoTagJoin (n := NN - 2) (by omega)).measurable).const_mul _
  have hG : Measurable fun z : ℕ ×
      (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin (NN - 2) → Cell × Fin 2)) =>
      (Real.sqrt (E.weight z.1 * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) *
        h z.1 (twoTagJoin (n := NN - 2) (by omega) z.2) :=
    measurable_from_prod_countable_right hk
  have hr : Measurable fun p : (Cell × Cell) × ColumnIndex' (NN - 2) =>
      ((p.2.1, twoTagArrange (NN - 2) (p.1, p.2.2)) : ℕ ×
        (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin (NN - 2) → Cell × Fin 2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((twoTagArrange (NN - 2)).measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact hG.comp hr

theorem eNorm_sq_twoEntry (k : ℕ) (z : ℂ) :
    ‖(Real.sqrt (E.weight k * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) * z‖ₑ ^ 2 =
      ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) * ‖z‖ₑ ^ 2 := by
  rw [eNorm_mul, mul_pow, ← ofReal_norm (Complex.ofReal _),
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)),
    mul_assoc, ENNReal.ofReal_mul (E.weight_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- **Two-tag column norm.** -/
theorem lintegral_twoLevelColumnFun (hN : 2 ≤ NN) (h : ℕ → SpaceSpinL2 S NN) :
    ∫⁻ p, ‖uncurry (E.twoLevelColumnFun hN h) p‖ₑ ^ 2
        ∂(((cellMeasure S).prod (cellMeasure S)).prod (columnMeasure' S (NN - 2))) =
      ∑' k, ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) *
        ∫⁻ c, ‖h k c‖ₑ ^ 2 ∂fermionConfigMeasure S NN := by
  have hmeas := (E.twoLevelColumnFun_stronglyMeasurable hN h).measurable.eNorm.pow_const 2
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hψ (k : ℕ) : Measurable fun c => ‖h k c‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable (h k)).measurable.eNorm.pow_const 2
  have hz (k : ℕ) : Measurable fun p : (Cell × Cell) ×
      (Fin 2 × (Fin 2 × (Fin (NN - 2) → Cell × Fin 2))) =>
      ‖h k (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) p))‖ₑ ^ 2 :=
    (hψ k).comp ((twoTagJoin (n := NN - 2) (by omega)).measurable.comp
      (twoTagArrange (NN - 2)).measurable)
  have hin (xy : Cell × Cell) :
      ∫⁻ p, ‖uncurry (E.twoLevelColumnFun hN h) (xy, p)‖ₑ ^ 2 ∂columnMeasure' S (NN - 2) =
        ∑' k, ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) *
          ∫⁻ z, ‖h k (twoTagJoin (n := NN - 2) (by omega)
              (twoTagArrange (NN - 2) (xy, z)))‖ₑ ^ 2
            ∂((Measure.count : Measure (Fin 2)).prod
              ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S (NN - 2)))) := by
    have hm : Measurable fun p : ColumnIndex' (NN - 2) =>
        ‖uncurry (E.twoLevelColumnFun hN h) (xy, p)‖ₑ ^ 2 := hmeas.comp measurable_prodMk_left
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
    refine tsum_congr fun k => ?_
    have hzx : Measurable fun z : Fin 2 × (Fin 2 × (Fin (NN - 2) → Cell × Fin 2)) =>
        ‖h k (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, z)))‖ₑ ^ 2 :=
      (hz k).comp measurable_prodMk_left
    have hpt (z : Fin 2 × (Fin 2 × (Fin (NN - 2) → Cell × Fin 2))) :
        ‖uncurry (E.twoLevelColumnFun hN h) (xy, (k, z))‖ₑ ^ 2 =
          ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) *
            ‖h k (twoTagJoin (n := NN - 2) (by omega)
              (twoTagArrange (NN - 2) (xy, z)))‖ₑ ^ 2 :=
      E.eNorm_sq_twoEntry k _
    rw [lintegral_congr hpt, lintegral_const_mul _ hzx]
  simp_rw [hin]
  rw [lintegral_tsum fun k => (((hz k).lintegral_prod_right').const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ (hz k).lintegral_prod_right', ← lintegral_prod _ (hz k).aemeasurable,
    (measurePreserving_twoTagJoin_arrange S (n := NN - 2) (by omega)).lintegral_comp (hψ k)]

theorem twoLevelColumnFun_lintegral_lt_top (hN : 2 ≤ NN) (h : ℕ → SpaceSpinL2 S NN) :
    ∫⁻ p, ‖uncurry (E.twoLevelColumnFun hN h) p‖ₑ ^ 2
        ∂(((cellMeasure S).prod (cellMeasure S)).prod (columnMeasure' S (NN - 2))) < ∞ := by
  rw [E.lintegral_twoLevelColumnFun hN h]
  simp_rw [mul_assoc]
  exact E.tsum_weight_lt_top fun k => ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lintegral_sq_lt_top' (h k)))

theorem twoLevelColumn_memLp (hN : 2 ≤ NN) (h : ℕ → SpaceSpinL2 S NN) :
    MemLp (E.twoLevelColumn hN h) 2 ((cellMeasure S).prod (cellMeasure S)) :=
  memLp_curryL2 (E.twoLevelColumnFun_stronglyMeasurable hN h)
    (E.twoLevelColumnFun_lintegral_lt_top hN h)

/-! ## S0.8: the two-tag graph equation -/

/-- The column of `-½Δ` in the first tag `x`. -/
def twoTagKinFirst (hN : 2 ≤ NN) : Cell × Cell → ColumnSpace' S (NN - 2) :=
  E.twoLevelColumn hN fun k => tagKinOp S (tagSlotFirst (n := NN - 2) (by omega)) (E.cell.ψ k)

/-- The column of `-½Δ` in the second tag `y`. -/
def twoTagKinSecond (hN : 2 ≤ NN) : Cell × Cell → ColumnSpace' S (NN - 2) :=
  E.twoLevelColumn hN fun k => tagKinOp S (tagSlotSecond (n := NN - 2) (by omega)) (E.cell.ψ k)

/-- The column of the kinetic operator of the `N - 2` spectators. -/
def twoRestKinColumn (hN : 2 ≤ NN) : Cell × Cell → ColumnSpace' S (NN - 2) :=
  E.twoLevelColumn hN fun k => twoRestKinOp S (tagSlotFirst (n := NN - 2) (by omega))
    (tagSlotSecond (n := NN - 2) (by omega)) (E.cell.ψ k)

/-- Entries of the two-tag potential column: the conducting-Ewald Coulomb energy with both tags
inserted, times the column entry. -/
def twoPotentialColumnFun (hN : 2 ≤ NN) (xy : Cell × Cell) (p : ColumnIndex' (NN - 2)) : ℂ :=
  (Real.sqrt (E.weight p.1 * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) *
    ((coulomb M l hl E.cell.green (twoTagJoin (n := NN - 2) (by omega)
        (((xy.1, p.2.1), (xy.2, p.2.2.1)), p.2.2.2)) : ℂ) *
      E.cell.ψ p.1 (twoTagJoin (n := NN - 2) (by omega)
        (((xy.1, p.2.1), (xy.2, p.2.2.1)), p.2.2.2)))

/-- The column of `U(x, y; ·) F₂`. -/
def twoPotentialColumn (hN : 2 ≤ NN) : Cell × Cell → ColumnSpace' S (NN - 2) :=
  curryL2 _ (E.twoPotentialColumnFun hN)

/-- **Two-tag graph equation (S0.8, (In-eq)).** For almost every pair of tag positions
`(x, y)`, the two-annihilation column of the ground ensemble satisfies
`(-½Δ_x - ½Δ_y + K_spec + U(x, y; ·)) F₂(x, y) = E₀ F₂(x, y)` in `ColumnSpace' S (N - 2)`. -/
theorem twoColumn_graph (hN : 2 ≤ NN) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)),
      E.twoTagKinFirst hN xy + E.twoTagKinSecond hN xy + E.twoRestKinColumn hN xy +
          E.twoPotentialColumn hN xy = (E.groundEnergy : ℂ) • E.twoColumn hN xy := by
  have hN2 : NN = (NN - 2) + 2 := by omega
  let i₁ := tagSlotFirst (n := NN - 2) hN2
  let i₂ := tagSlotSecond (n := NN - 2) hN2
  have hk : ∀ k, ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)),
      ∀ᵐ z ∂((Measure.count : Measure (Fin 2)).prod
          ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S (NN - 2)))),
      E.twoLevelColumnFun hN (fun k => tagKinOp S i₁ (E.cell.ψ k)) xy (k, z) +
        E.twoLevelColumnFun hN (fun k => tagKinOp S i₂ (E.cell.ψ k)) xy (k, z) +
          E.twoLevelColumnFun hN (fun k => twoRestKinOp S i₁ i₂ (E.cell.ψ k)) xy (k, z) +
            E.twoPotentialColumnFun hN xy (k, z) =
        (E.groundEnergy : ℂ) * E.twoColumnFun hN xy (k, z) := by
    intro k
    by_cases hw : E.weight k = 0
    · exact ae_of_all _ fun xy => ae_of_all _ fun z => by
        simp [twoLevelColumnFun, twoPotentialColumnFun, twoColumnFun, hw]
    · let P : (Fin NN → Cell × Fin 2) → Prop := fun c =>
        tagKinOp S i₁ (E.cell.ψ k) c + tagKinOp S i₂ (E.cell.ψ k) c +
            twoRestKinOp S i₁ i₂ (E.cell.ψ k) c +
          (coulomb M l hl E.cell.green c : ℂ) * E.cell.ψ k c =
            (E.groundEnergy : ℂ) * E.cell.ψ k c
      have heig : ∀ᵐ c ∂fermionConfigMeasure S NN,
          sectorKinOp _ (E.cell.ψ k) (E.cell.graph k) c +
              (coulomb M l hl E.cell.green c : ℂ) * E.cell.ψ k c =
            (E.groundEnergy : ℂ) * E.cell.ψ k c := by
        have h := E.cell.eigen k
        rw [E.energy_eq_groundEnergy hw] at h
        exact h
      have hsplit : ∀ᵐ c ∂fermionConfigMeasure S NN,
          sectorKinOp S (E.cell.ψ k) (E.cell.graph k) c =
            tagKinOp S i₁ (E.cell.ψ k) c + tagKinOp S i₂ (E.cell.ψ k) c +
              twoRestKinOp S i₁ i₂ (E.cell.ψ k) c := by
        rw [sectorKinOp_split_two S i₁ i₂ (E.cell.graph k)]
        filter_upwards [Lp.coeFn_add (tagKinOp S i₁ (E.cell.ψ k) + tagKinOp S i₂ (E.cell.ψ k))
            (twoRestKinOp S i₁ i₂ (E.cell.ψ k)),
          Lp.coeFn_add (tagKinOp S i₁ (E.cell.ψ k)) (tagKinOp S i₂ (E.cell.ψ k))] with c h1 h2
        rw [h1, Pi.add_apply, h2, Pi.add_apply]
      have hP : ∀ᵐ c ∂fermionConfigMeasure S NN, P c := by
        filter_upwards [heig, hsplit] with c e1 e2
        rw [e2] at e1
        exact e1
      filter_upwards [ae_twoTagSlice S hN2 hP] with xy hxy
      filter_upwards [hxy] with z hz
      simp only [twoLevelColumnFun, twoPotentialColumnFun, twoColumnFun]
      change P (twoTagJoin hN2 (((xy.1, z.1), (xy.2, z.2.1)), z.2.2)) at hz
      simp only [P] at hz
      linear_combination (Real.sqrt (E.weight k * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) * hz
  have hall := ae_all_iff.2 hk
  have hT₁ := ae_memLp_slice (E.twoLevelColumnFun_stronglyMeasurable hN _)
    (E.twoLevelColumnFun_lintegral_lt_top hN fun k => tagKinOp S i₁ (E.cell.ψ k))
  have hT₂ := ae_memLp_slice (E.twoLevelColumnFun_stronglyMeasurable hN _)
    (E.twoLevelColumnFun_lintegral_lt_top hN fun k => tagKinOp S i₂ (E.cell.ψ k))
  have hR := ae_memLp_slice (E.twoLevelColumnFun_stronglyMeasurable hN _)
    (E.twoLevelColumnFun_lintegral_lt_top hN fun k => twoRestKinOp S i₁ i₂ (E.cell.ψ k))
  have hC := ae_memLp_slice (E.twoLevelColumnFun_stronglyMeasurable hN _)
    (E.twoLevelColumnFun_lintegral_lt_top hN E.cell.ψ)
  filter_upwards [hall, hT₁, hT₂, hR, hC] with xy hxy hT₁x hT₂x hRx hCx
  have heq : ∀ᵐ p ∂columnMeasure' S (NN - 2),
      E.twoLevelColumnFun hN (fun k => tagKinOp S i₁ (E.cell.ψ k)) xy p +
        E.twoLevelColumnFun hN (fun k => tagKinOp S i₂ (E.cell.ψ k)) xy p +
          E.twoLevelColumnFun hN (fun k => twoRestKinOp S i₁ i₂ (E.cell.ψ k)) xy p +
            E.twoPotentialColumnFun hN xy p =
        (E.groundEnergy : ℂ) * E.twoColumnFun hN xy p :=
    ae_columnMeasure' (P := fun p =>
      E.twoLevelColumnFun hN (fun k => tagKinOp S i₁ (E.cell.ψ k)) xy p +
        E.twoLevelColumnFun hN (fun k => tagKinOp S i₂ (E.cell.ψ k)) xy p +
          E.twoLevelColumnFun hN (fun k => twoRestKinOp S i₁ i₂ (E.cell.ψ k)) xy p +
            E.twoPotentialColumnFun hN xy p =
        (E.groundEnergy : ℂ) * E.twoColumnFun hN xy p) hxy
  have hCx' : MemLp (E.twoColumnFun hN xy) 2 (columnMeasure' S (NN - 2)) := hCx
  have hV : MemLp (E.twoPotentialColumnFun hN xy) 2 (columnMeasure' S (NN - 2)) := by
    refine ((hCx'.const_smul (E.groundEnergy : ℂ)).sub ((hT₁x.add hT₂x).add hRx)).ae_eq ?_
    filter_upwards [heq] with p hp
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hp
  rw [twoTagKinFirst, twoTagKinSecond, twoRestKinColumn, twoLevelColumn, twoLevelColumn,
    twoLevelColumn, twoPotentialColumn, twoColumn,
    curryL2_of_memLp hT₁x, curryL2_of_memLp hT₂x, curryL2_of_memLp hRx, curryL2_of_memLp hV,
    curryL2_of_memLp (f := E.twoColumnFun hN) hCx',
    ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add,
    ← MemLp.toLp_const_smul (E.groundEnergy : ℂ) (f := E.twoColumnFun hN xy) hCx']
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [heq] with p hp
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hp

end GroundCell

end ThermalCrystals.Ground
