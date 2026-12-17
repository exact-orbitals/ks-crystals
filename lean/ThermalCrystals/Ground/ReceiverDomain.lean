import ThermalCrystals.Ground.SpectatorFormDensity

/-!
# The spectator form domain does not depend on the receiver

`SpectatorFormDomain E z v` asks for antisymmetric `H¹` slices, a finite rest kinetic form and a
finite Coulomb form with the tag (receiver) at `z`. Only the last field names the receiver. The
tagged Coulomb potential at any receiver is form-bounded by the kinetic form on every slice
(`GroundCell.taggedCoulomb_form_bound`), with constants that do not depend on the slice, so the
Coulomb form at any other receiver is finite as well.

* `column_absWeight_form_bound`: the column lift of a sector form bound. If `∫ |W| |u|² ≤
  a · Re sectorKin(u, u) + b ‖u‖²` for every `u ∈ H¹` of the spectator sector, then
  `∫ |W| |v|² ≤ a · columnKinForm v + b ‖v‖²` for every column vector with `H¹` slices and
  summable kinetic form, and the integrand is integrable on the column index.
* `GroundCell.columnCoulomb_abs_form_bound`:
  the same for the tagged Coulomb potential at a receiver `z'`, on a vector of the form domain at
  any receiver `z`.
* `spectatorFormDomain_receiver`, `spectatorOperatorDomain_receiver`: the form domain and the
  operator domain at the receiver `z` are contained in those at any receiver `z'`.
* `GroundCell.column_mem_operatorDomain_receiver`, `GroundCell.column_mem_formDomain_receiver`:
  for almost every tag position, the ground column is in the domain at every receiver.
* `countForm_eq_norm_sq_of_no_spectator`: the count form of a vector with no spectator in the
  patch is its squared norm.

Proof of the lift. The integrand is nonnegative, so its integral over the column index is the sum
over levels and tag spins of the slice integrals (Tonelli). Each slice integral is bounded by the
sector form bound, and the bounds are summable because the kinetic form and the squared norm of
the column vector are the sums of those of its slices.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private lintegral_columnMeasure_slices from ThermalCrystals.Ground.SpectatorFormDensity

/-! ## Column lift of a sector form bound -/

section ColumnLift

variable {S : Lattice} {n : ℕ}

/-- A function of the spectator configuration that is almost everywhere strongly measurable on
the spectators is almost everywhere strongly measurable on the column index. -/
theorem aestronglyMeasurable_spectatorWeight {W : (Fin n → Cell × Fin 2) → ℝ}
    (hW : AEStronglyMeasurable W (fermionConfigMeasure S n)) :
    AEStronglyMeasurable (fun p : ColumnIndex n => W p.2.2) (columnMeasure S n) :=
  (hW.comp_snd (μ := (Measure.count : Measure (Fin 2)))).comp_snd
    (μ := (Measure.count : Measure ℕ))

/-- **Column lift of a sector form bound.** Let `W` be a weight of the spectator configuration
with `∫ |W| |u|² ≤ a · Re sectorKin(u, u) + b ‖u‖²` for every `u` of the physical `H¹` form
domain of the spectator sector, the integrand being integrable. Then for every column vector `v`
with `H¹` slices and summable kinetic form, `|W| |v|²` is integrable on the column index and
`∫ |W| |v|² ≤ a · columnKinForm v + b ‖v‖²`. No sign condition on `a`, `b` is needed. -/
theorem column_absWeight_form_bound {W : (Fin n → Cell × Fin 2) → ℝ}
    (hW : AEStronglyMeasurable W (fermionConfigMeasure S n)) {a b : ℝ}
    (hab : ∀ u : SpaceSpinL2 S n, sectorMemH1 S u →
      Integrable (fun q => |W q| * ‖u q‖ ^ 2) (fermionConfigMeasure S n) ∧
      (∫ q, |W q| * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) ≤
        a * (sectorKin S u u).re + b * ‖u‖ ^ 2)
    {v : ColumnSpace S n} (h1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice v k σ))
    (hK : Summable fun k =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) :
    Integrable (fun p : ColumnIndex n => |W p.2.2| * ‖v p‖ ^ 2) (columnMeasure S n) ∧
    (∫ p, |W p.2.2| * ‖v p‖ ^ 2 ∂columnMeasure S n) ≤ a * columnKinForm v + b * ‖v‖ ^ 2 := by
  -- the slice integrals and their bounds
  let J : ℕ → ℝ := fun k => ∑ σ : Fin 2,
    ∫ q, |W q| * ‖columnSlice v k σ q‖ ^ 2 ∂fermionConfigMeasure S n
  let B : ℕ → ℝ := fun k =>
    a * (∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) +
      b * ∑ σ : Fin 2, ‖columnSlice v k σ‖ ^ 2
  have hB : HasSum B (a * columnKinForm v + b * ‖v‖ ^ 2) :=
    (hK.hasSum.mul_left a).add ((hasSum_norm_sq_columnSlice v).mul_left b)
  have hI0 : ∀ (k : ℕ) (σ : Fin 2),
      0 ≤ ∫ q, |W q| * ‖columnSlice v k σ q‖ ^ 2 ∂fermionConfigMeasure S n :=
    fun k σ => integral_nonneg fun q => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hJ0 : ∀ k, 0 ≤ J k := fun k => Finset.sum_nonneg fun σ _ => hI0 k σ
  have hJB : ∀ k, J k ≤ B k := by
    intro k
    change (∑ σ : Fin 2, ∫ q, |W q| * ‖columnSlice v k σ q‖ ^ 2 ∂fermionConfigMeasure S n) ≤
      a * (∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) +
        b * ∑ σ : Fin 2, ‖columnSlice v k σ‖ ^ 2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => (hab _ (h1 k σ)).2
  have hJs : Summable J := Summable.of_nonneg_of_le hJ0 hJB hB.summable
  -- measurability on the column index
  have hm : AEStronglyMeasurable (fun p : ColumnIndex n => |W p.2.2| * ‖v p‖ ^ 2)
      (columnMeasure S n) :=
    (aestronglyMeasurable_spectatorWeight hW).norm.mul ((Lp.aestronglyMeasurable v).norm.pow 2)
  -- Tonelli over the slices
  have hfin : HasFiniteIntegral (fun p : ColumnIndex n => |W p.2.2| * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun p => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hmk : (fun p : ColumnIndex n => ENNReal.ofReal (|W p.2.2| * ‖v p‖ ^ 2))
        =ᵐ[columnMeasure S n] fun p => ENNReal.ofReal (|hW.mk W p.2.2| * ‖v p‖ ^ 2) :=
      ae_columnMeasure_iff.2 fun k σ => hW.ae_eq_mk.mono fun q hq => by
        change ENNReal.ofReal (|W q| * ‖v (k, σ, q)‖ ^ 2) =
          ENNReal.ofReal (|hW.mk W q| * ‖v (k, σ, q)‖ ^ 2)
        rw [hq]
    have hmeas : Measurable fun p : ColumnIndex n =>
        ENNReal.ofReal (|hW.mk W p.2.2| * ‖v p‖ ^ 2) :=
      (((hW.stronglyMeasurable_mk.measurable.comp (measurable_snd.comp measurable_snd)).norm).mul
        ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2)).ennreal_ofReal
    have hslice : ∀ (k : ℕ) (σ : Fin 2),
        ∫⁻ q, ENNReal.ofReal (|hW.mk W q| * ‖v (k, σ, q)‖ ^ 2) ∂fermionConfigMeasure S n =
          ENNReal.ofReal
            (∫ q, |W q| * ‖columnSlice v k σ q‖ ^ 2 ∂fermionConfigMeasure S n) := by
      intro k σ
      rw [ofReal_integral_eq_lintegral_ofReal (hab _ (h1 k σ)).1
        (ae_of_all _ fun q => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      refine lintegral_congr_ae ?_
      filter_upwards [hW.ae_eq_mk, columnSlice_ae v k σ] with q e1 e2
      rw [← e1, e2]
    have hlevel : ∀ k : ℕ,
        ∑ σ : Fin 2, ∫⁻ q, ENNReal.ofReal (|hW.mk W q| * ‖v (k, σ, q)‖ ^ 2)
          ∂fermionConfigMeasure S n = ENNReal.ofReal (J k) := by
      intro k
      rw [Finset.sum_congr rfl fun σ _ => hslice k σ]
      exact (ENNReal.ofReal_sum_of_nonneg fun σ _ => hI0 k σ).symm
    rw [lintegral_congr_ae hmk, lintegral_columnMeasure_slices hmeas, tsum_congr hlevel,
      ← ENNReal.ofReal_tsum_of_nonneg hJ0 hJs]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun p : ColumnIndex n => |W p.2.2| * ‖v p‖ ^ 2) (columnMeasure S n) :=
    ⟨hm, hfin⟩
  refine ⟨hint, ?_⟩
  have hJsum : HasSum J (∫ p, |W p.2.2| * ‖v p‖ ^ 2 ∂columnMeasure S n) := by
    refine (hasSum_integral_columnSlices hint).congr_fun fun k =>
      Finset.sum_congr rfl fun σ _ => ?_
    refine integral_congr_ae ?_
    filter_upwards [columnSlice_ae v k σ] with q hq
    rw [hq]
  exact hasSum_le hJB hJsum hB

end ColumnLift

/-! ## The tagged Coulomb potential on the column space -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

section Receiver

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l

/-- The tagged Coulomb potential at the receiver `z`, read on the column index, is almost
everywhere strongly measurable, for every receiver `z`. -/
theorem GroundCell.columnCoulomb_aestronglyMeasurable (E : GroundCell M l hl) (z : Cell) :
    AEStronglyMeasurable (fun p : ColumnIndex n =>
      coulomb M l hl E.cell.green (tagJoin hN ((z, p.2.1), p.2.2))) (columnMeasure S n) := by
  have h := aestronglyMeasurable_spectatorWeight (E.taggedCoulomb_aestronglyMeasurable z)
  refine h.congr (ae_of_all _ fun p => ?_)
  exact (coulomb_tagJoin_spin M l hl E.cell.green z p.2.1 p.2.2).symm

/-- **Form bound for the tagged Coulomb potential on the column space, with given constants.**
If `a`, `b` are constants of the sector form bound at the receiver `z'` (as produced by
`GroundCell.taggedCoulomb_form_bound E z'`), then for every column vector `v` of the form domain
at any receiver `z`, the absolute Coulomb integrand with the tag at `z'` is integrable on the
column index and `∫ |U_{z'}| |v|² ≤ a · columnKinForm v + b ‖v‖²`. -/
theorem GroundCell.columnCoulomb_abs_form_bound (E : GroundCell M l hl) (z' : Cell) {a b : ℝ}
    (hab : ∀ u : SpaceSpinL2 S n, sectorMemH1 S u →
      Integrable (fun q => |coulomb M l hl E.cell.green (tagJoin hN ((z', 0), q))| * ‖u q‖ ^ 2)
        (fermionConfigMeasure S n) ∧
      (∫ q, |coulomb M l hl E.cell.green (tagJoin hN ((z', 0), q))| * ‖u q‖ ^ 2
          ∂fermionConfigMeasure S n) ≤ a * (sectorKin S u u).re + b * ‖u‖ ^ 2)
    {z : Cell} {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) :
    Integrable (fun p : ColumnIndex n =>
      |coulomb M l hl E.cell.green (tagJoin hN ((z', p.2.1), p.2.2))| * ‖v p‖ ^ 2)
      (columnMeasure S n) ∧
    (∫ p, |coulomb M l hl E.cell.green (tagJoin hN ((z', p.2.1), p.2.2))| * ‖v p‖ ^ 2
        ∂columnMeasure S n) ≤ a * columnKinForm v + b * ‖v‖ ^ 2 := by
  have key := column_absWeight_form_bound (E.taggedCoulomb_aestronglyMeasurable z') hab
    hv.memH1 hv.kin_summable
  have e : (fun p : ColumnIndex n =>
      |coulomb M l hl E.cell.green (tagJoin hN ((z', p.2.1), p.2.2))| * ‖v p‖ ^ 2) =
      fun p : ColumnIndex n =>
        |coulomb M l hl E.cell.green (tagJoin hN ((z', 0), p.2.2))| * ‖v p‖ ^ 2 := by
    funext p
    rw [coulomb_tagJoin_spin M l hl E.cell.green z' p.2.1 p.2.2]
  rw [e]
  exact key

end Receiver

/-! ## Independence of the receiver -/

/-- **The form domain of the spectator form does not depend on the receiver.** Only the field
`coulomb_integrable` names the receiver, and the tagged Coulomb potential at any receiver is
form-bounded by the kinetic form on every slice, with constants that do not depend on the
slice. -/
theorem spectatorFormDomain_receiver {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (z z' : Cell)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) (hv : SpectatorFormDomain E z v) :
    SpectatorFormDomain E z' v := by
  obtain ⟨a, b, -, -, hab⟩ := E.taggedCoulomb_form_bound z'
  have habs := (E.columnCoulomb_abs_form_bound z' hab hv).1
  exact
    { fermion := hv.fermion
      memH1 := hv.memH1
      kin_summable := hv.kin_summable
      coulomb_integrable := habs.mono'
        ((E.columnCoulomb_aestronglyMeasurable z').mul
          ((Lp.aestronglyMeasurable v).norm.pow 2))
        (ae_of_all _ fun p => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v p‖)]) }

/-- **The operator domain of the spectator form does not depend on the receiver**: the field
`memH2` does not name the receiver. -/
theorem spectatorOperatorDomain_receiver {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (z z' : Cell)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) (hv : SpectatorOperatorDomain E z v) :
    SpectatorOperatorDomain E z' v :=
  { toSpectatorFormDomain := spectatorFormDomain_receiver E z z' v hv.toSpectatorFormDomain
    memH2 := hv.memH2 }

/-- **The ground column is in the operator domain at every receiver**, for almost every tag
position. -/
theorem GroundCell.column_mem_operatorDomain_receiver (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), ∀ z' : Cell,
      SpectatorOperatorDomain E z' (E.column x) := by
  filter_upwards [E.column_mem_operatorDomain] with x hx z'
  exact spectatorOperatorDomain_receiver E x z' _ hx

/-- **The ground column is in the form domain at every receiver**, for almost every tag
position. -/
theorem GroundCell.column_mem_formDomain_receiver (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), ∀ z' : Cell,
      SpectatorFormDomain E z' (E.column x) := by
  filter_upwards [E.column_mem_operatorDomain_receiver] with x hx z'
  exact (hx z').toSpectatorFormDomain

/-! ## The count form without spectators in the patch -/

/-- The count form of a vector with no spectator in the patch is its squared norm. -/
theorem countForm_eq_norm_sq_of_no_spectator {S : Lattice} {n : ℕ} (U : Set Cell)
    (v : ColumnSpace S n)
    (h : ∀ᵐ p ∂columnMeasure S n, v p ≠ 0 → taggedCount U p.2.2 = 0) :
    countForm U v = ‖v‖ ^ 2 := by
  have hn : ‖v‖ ^ 2 = ∫ p, ‖v p‖ ^ 2 ∂columnMeasure S n := by
    have h' := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h'
  rw [hn]
  unfold countForm
  refine integral_congr_ae (h.mono fun p hp => ?_)
  by_cases hv : v p = 0
  · simp [hv]
  · simp [hp hv]

end ThermalCrystals.Ground
