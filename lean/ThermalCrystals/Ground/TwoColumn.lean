import ThermalCrystals.Ground.TaggedColumn

/-!
# The two-annihilation column of a ground ensemble

For at least two electrons, split off two ordered space-spin tags. The resulting column has
entries `√(w_k N (N - 1)) ψ_k((x, σ), (y, τ), q)`, with ensemble level, both spins and the
remaining configuration as its fibre coordinates. Its squared norm integrates to `N (N - 1)`.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Index of a two-column entry: ensemble level, two tag spins and spectators. -/
abbrev ColumnIndex' (n : ℕ) := ℕ × (Fin 2 × (Fin 2 × (Fin n → Cell × Fin 2)))

/-- Counting measure on levels and spins, physical product measure on spectators. -/
abbrev columnMeasure' (S : Lattice) (n : ℕ) : Measure (ColumnIndex' n) :=
  (Measure.count : Measure ℕ).prod
    ((Measure.count : Measure (Fin 2)).prod
      ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)))

/-- The Hilbert space of one two-column value. -/
abbrev ColumnSpace' (S : Lattice) (n : ℕ) := Lp ℂ 2 (columnMeasure' S n)

section TwoTagSplit

variable {N n : ℕ}

/-- Reinsert two ordered tags in front of `n` spectators. -/
def twoTagJoin (hN : N = n + 2) :
    (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin n → Cell × Fin 2)) ≃ᵐ
      (Fin N → Cell × Fin 2) :=
  have hN' : N = (n + 1) + 1 := by omega
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl (Cell × Fin 2)).prodCongr (tagJoin (N := n + 1) (n := n) rfl)).trans
      (tagJoin hN'))

theorem measurePreserving_twoTagJoin (S : Lattice) (hN : N = n + 2) :
    MeasurePreserving (twoTagJoin hN)
      (((spaceSpinMeasure S).prod (spaceSpinMeasure S)).prod (fermionConfigMeasure S n))
      (fermionConfigMeasure S N) := by
  have hN' : N = (n + 1) + 1 := by omega
  exact (measurePreserving_tagJoin S hN').comp
    (((MeasurePreserving.id (spaceSpinMeasure S)).prod
      (measurePreserving_tagJoin S (N := n + 1) (n := n) rfl)).comp
        (measurePreserving_prodAssoc (spaceSpinMeasure S) (spaceSpinMeasure S)
          (fermionConfigMeasure S n)))

/-- Reorder two positions, two spins and spectators into two space-spin tags and spectators. -/
private def twoTagSplit (n : ℕ) :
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

private theorem measurePreserving_twoTagSplit (S : Lattice) (n : ℕ) :
    MeasurePreserving (twoTagSplit n)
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
  refine ⟨(twoTagSplit n).measurable, ?_⟩
  rw [← h.map_eq]
  congr 1

end TwoTagSplit

private theorem lintegral_sq_lt_top_twoColumn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : ∫⁻ c, ‖g c‖ₑ ^ 2 ∂μ < ∞ :=
  (memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)

private theorem lintegral_sq_eq_twoColumn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : ∫⁻ c, ‖g c‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h := norm_sq_toLp (Lp.memLp g)
  rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable g)] at h
  rw [h, ENNReal.ofReal_toReal (lintegral_sq_lt_top_twoColumn g).ne]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "N" => M.q * l ^ 3

/-- Entries of the two-annihilation column at positions `(x, y)`. -/
def twoColumnFun (hN : 2 ≤ N) (xy : Cell × Cell) (p : ColumnIndex' (N - 2)) : ℂ :=
  (Real.sqrt (E.weight p.1 * (N : ℕ) * (N - 1 : ℕ)) : ℂ) *
    E.cell.ψ p.1 (twoTagJoin (n := N - 2) (by omega)
      (((xy.1, p.2.1), (xy.2, p.2.2.1)), p.2.2.2))

/-- The two-annihilation column, carrying `√(N (N - 1))` and the ensemble weights. -/
def twoColumn (hN : 2 ≤ N) : Cell × Cell → ColumnSpace' S (N - 2) :=
  curryL2 _ (E.twoColumnFun hN)

set_option maxHeartbeats 400000 in
theorem twoColumnFun_stronglyMeasurable (hN : 2 ≤ N) :
    StronglyMeasurable (uncurry (E.twoColumnFun hN)) := by
  apply Measurable.stronglyMeasurable
  have hk (k : ℕ) : Measurable fun w :
      (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin (N - 2) → Cell × Fin 2)) =>
      (Real.sqrt (E.weight k * (N : ℕ) * (N - 1 : ℕ)) : ℂ) *
        E.cell.ψ k (twoTagJoin (n := N - 2) (by omega) w) :=
    ((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.comp
      (twoTagJoin (n := N - 2) (by omega)).measurable).const_mul _
  have hG : Measurable fun z : ℕ ×
      (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin (N - 2) → Cell × Fin 2)) =>
      (Real.sqrt (E.weight z.1 * (N : ℕ) * (N - 1 : ℕ)) : ℂ) *
        E.cell.ψ z.1 (twoTagJoin (n := N - 2) (by omega) z.2) :=
    measurable_from_prod_countable_right hk
  have hr : Measurable fun p : (Cell × Cell) × ColumnIndex' (N - 2) =>
      ((p.2.1, twoTagSplit (N - 2) (p.1, p.2.2)) : ℕ ×
        (((Cell × Fin 2) × (Cell × Fin 2)) × (Fin (N - 2) → Cell × Fin 2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((twoTagSplit (N - 2)).measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact hG.comp hr

private theorem eNorm_sq_twoColumnFun (hN : 2 ≤ N) (xy : Cell × Cell)
    (p : ColumnIndex' (N - 2)) :
    ‖E.twoColumnFun hN xy p‖ₑ ^ 2 = ENNReal.ofReal (E.weight p.1) * (N : ℕ) * (N - 1 : ℕ) *
      ‖E.cell.ψ p.1 (twoTagJoin (n := N - 2) (by omega)
        (((xy.1, p.2.1), (xy.2, p.2.2.1)), p.2.2.2))‖ₑ ^ 2 := by
  rw [twoColumnFun, eNorm_mul, mul_pow, ← ofReal_norm (Complex.ofReal _),
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (E.weight_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem lintegral_twoSlices (hN : 2 ≤ N)
    {G : (Fin N → Cell × Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ xy, ∫⁻ z, G (twoTagJoin (n := N - 2) (by omega) (twoTagSplit (N - 2) (xy, z)))
        ∂((Measure.count : Measure (Fin 2)).prod
          ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S (N - 2))))
        ∂((cellMeasure S).prod (cellMeasure S)) =
      ∫⁻ c, G c ∂fermionConfigMeasure S N := by
  have hmp := (@measurePreserving_twoTagJoin N (N - 2) S (by omega)).comp
    (measurePreserving_twoTagSplit S (N - 2))
  have hGj : Measurable fun p : (Cell × Cell) ×
      (Fin 2 × (Fin 2 × (Fin (N - 2) → Cell × Fin 2))) =>
      G (twoTagJoin (n := N - 2) (by omega) (twoTagSplit (N - 2) p)) :=
    hG.comp ((twoTagJoin (n := N - 2) (by omega)).measurable.comp (twoTagSplit (N - 2)).measurable)
  rw [← hmp.lintegral_comp hG, ← lintegral_prod _ hGj.aemeasurable]
  rfl

/-- Total mass of the uncurried two-column entries. -/
theorem lintegral_twoColumnFun_total (hN : 2 ≤ N) :
    ∫⁻ p, ‖uncurry (E.twoColumnFun hN) p‖ₑ ^ 2
        ∂(((cellMeasure S).prod (cellMeasure S)).prod (columnMeasure' S (N - 2))) =
      (N : ℕ) * (N - 1 : ℕ) := by
  have hmeas := (E.twoColumnFun_stronglyMeasurable hN).measurable.eNorm.pow_const 2
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hψ (k : ℕ) : Measurable fun c => ‖E.cell.ψ k c‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable (E.cell.ψ k)).measurable.eNorm.pow_const 2
  have hz (k : ℕ) : Measurable fun p : (Cell × Cell) ×
      (Fin 2 × (Fin 2 × (Fin (N - 2) → Cell × Fin 2))) =>
      ‖E.cell.ψ k (twoTagJoin (n := N - 2) (by omega) (twoTagSplit (N - 2) p))‖ₑ ^ 2 :=
    (hψ k).comp ((twoTagJoin (n := N - 2) (by omega)).measurable.comp
      (twoTagSplit (N - 2)).measurable)
  have hin (xy : Cell × Cell) :
      ∫⁻ p, ‖uncurry (E.twoColumnFun hN) (xy, p)‖ₑ ^ 2 ∂columnMeasure' S (N - 2) =
        ∑' k, ENNReal.ofReal (E.weight k) * (N : ℕ) * (N - 1 : ℕ) *
          ∫⁻ z, ‖E.cell.ψ k (twoTagJoin (n := N - 2) (by omega)
              (twoTagSplit (N - 2) (xy, z)))‖ₑ ^ 2
            ∂((Measure.count : Measure (Fin 2)).prod
              ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S (N - 2)))) := by
    have hm : Measurable fun p : ColumnIndex' (N - 2) =>
        ‖uncurry (E.twoColumnFun hN) (xy, p)‖ₑ ^ 2 := hmeas.comp measurable_prodMk_left
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
    refine tsum_congr fun k => ?_
    have hzx : Measurable fun z : Fin 2 × (Fin 2 × (Fin (N - 2) → Cell × Fin 2)) =>
        ‖E.cell.ψ k (twoTagJoin (n := N - 2) (by omega) (twoTagSplit (N - 2) (xy, z)))‖ₑ ^ 2 :=
      (hz k).comp measurable_prodMk_left
    have hpt (z : Fin 2 × (Fin 2 × (Fin (N - 2) → Cell × Fin 2))) :
        ‖uncurry (E.twoColumnFun hN) (xy, (k, z))‖ₑ ^ 2 =
          ENNReal.ofReal (E.weight k) * (N : ℕ) * (N - 1 : ℕ) *
            ‖E.cell.ψ k (twoTagJoin (n := N - 2) (by omega)
              (twoTagSplit (N - 2) (xy, z)))‖ₑ ^ 2 := by
      exact E.eNorm_sq_twoColumnFun hN xy (k, z)
    rw [lintegral_congr hpt, lintegral_const_mul _ hzx]
  simp_rw [hin]
  rw [lintegral_tsum fun k => (((hz k).lintegral_prod_right').const_mul _).aemeasurable]
  have hlevel (k : ℕ) :
      ∫⁻ xy, ENNReal.ofReal (E.weight k) * (N : ℕ) * (N - 1 : ℕ) *
          ∫⁻ z, ‖E.cell.ψ k (twoTagJoin (n := N - 2) (by omega)
              (twoTagSplit (N - 2) (xy, z)))‖ₑ ^ 2
            ∂((Measure.count : Measure (Fin 2)).prod
              ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S (N - 2))))
          ∂((cellMeasure S).prod (cellMeasure S)) =
        ENNReal.ofReal (E.weight k) * (N : ℕ) * (N - 1 : ℕ) := by
    rw [lintegral_const_mul _ (hz k).lintegral_prod_right', lintegral_twoSlices hN (hψ k),
      lintegral_sq_eq_twoColumn, E.cell.ortho.norm_eq_one]
    simp
  refine (tsum_congr hlevel).trans ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg E.weight_nonneg
    E.weight_sum.summable, E.weight_sum.tsum_eq]
  simp

theorem twoColumnFun_lintegral_lt_top (hN : 2 ≤ N) :
    ∫⁻ p, ‖uncurry (E.twoColumnFun hN) p‖ₑ ^ 2
        ∂(((cellMeasure S).prod (cellMeasure S)).prod (columnMeasure' S (N - 2))) < ∞ := by
  rw [E.lintegral_twoColumnFun_total hN]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)

/-- The two-annihilation column is strongly measurable on the product cell. -/
theorem twoColumn_stronglyMeasurable (hN : 2 ≤ N) : StronglyMeasurable (E.twoColumn hN) :=
  stronglyMeasurable_curryL2 (E.twoColumnFun_stronglyMeasurable hN)

/-- The two-annihilation column is Bochner square integrable on the product cell. -/
theorem twoColumn_memLp (hN : 2 ≤ N) :
    MemLp (E.twoColumn hN) 2 ((cellMeasure S).prod (cellMeasure S)) :=
  memLp_curryL2 (E.twoColumnFun_stronglyMeasurable hN) (E.twoColumnFun_lintegral_lt_top hN)

/-- The two-column pair density has mass `N (N - 1)`. -/
theorem lintegral_twoColumn (hN : 2 ≤ N) :
    ∫⁻ xy, ‖E.twoColumn hN xy‖ₑ ^ 2 ∂((cellMeasure S).prod (cellMeasure S)) =
      (N : ℕ) * (N - 1 : ℕ) := by
  rw [twoColumn, lintegral_eNorm_sq_curryL2 (E.twoColumnFun_stronglyMeasurable hN)
    (E.twoColumnFun_lintegral_lt_top hN), E.lintegral_twoColumnFun_total hN]

end GroundCell

end ThermalCrystals.Ground
